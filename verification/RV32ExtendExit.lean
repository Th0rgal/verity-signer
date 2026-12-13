import verification.RV32AddressCopy
import verification.RV32KeygenFrame
import verification.RV32SpongeReturn

set_option autoImplicit false
namespace LeanKey.Machine.ExtendExit
open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanNative.RV32Block LeanKey.Fast

def pc (n : Nat) : UInt32 := if n = 18 then 0x600739fa else 0x600737c6 + (32*n).toUInt32

def ByteCode (fetch : Fetch) (i : Fin 18) : Prop :=
  CopyBlock.Block fetch (pc i.val) (pc (i.val+1)) (610+i.val.toUInt32) (482+i.val.toUInt32) (i.val < 17)

instance (f i) : Decidable (ByteCode f i) := by unfold ByteCode; infer_instance

def HeadCode (f : Fetch) : Prop :=
  fetchInst f 0x600737ac = some (.compact .add 9 0 10) ∧ CopyBlock.Call f 0x600737ae ∧
  fetchInst f 0x600737ba = some (.equality false false 9 8 0x24e) ∧
  fetchInst f 0x600737be = some (.immediate 10 0 Wipe.base) ∧
  fetchInst f 0x600737c2 = some (.immediate 8 10 0)

def reloads : List Assignment := [⟨10,.binary true .add 0 8⟩, ⟨1,.reload 12⟩,
  ⟨8,.reload 8⟩, ⟨9,.reload 4⟩, ⟨18,.reload 0⟩]

def PopCode (f : Fetch) : Prop := check f 0x600739fa reloads = true ∧
  fetchInst f 0x60073a04 = some (.addi 2 16) ∧ fetchInst f 0x60073a06 = some (.jr 1)

def Code (f : Fetch) := HeadCode f ∧ (∀ i, ByteCode f i) ∧ PopCode f
instance (f) : Decidable (Code f) := by unfold Code HeadCode PopCode; infer_instance

theorem copyRun {f} (bytes : ∀ i, ByteCode f i) (runtime : Loaded f Wipe.boxPC Wipe.boxBytes)
    {a : Writable} (permits : Wipe.Permits a) (l : Frame.Regs) (ptr : l 8 = Wipe.base)
    (d : RV32Memory.Bytes) (buf : Buf) (rep : Frame.Represents d buf) :
    ∃ last result, RV32Memory.run f a 316 ⟨⟨0x600737c6,l⟩,d⟩ = some ⟨⟨0x600739fa,last⟩,result⟩ ∧
      Preserved l last ∧ last 8 = Wipe.base ∧ Frame.Represents result (copy buf 610 482 18) ∧
      ∀ addr, Wipe.limit ≤ addr → result addr = d addr := by
  unfold copy; rw [ite_eq_left (by decide)]
  exact AddressCopy.loop 610 482 18 pc (fun n => decide (n < 17)) (fun n => 18*(18-n)-8) rfl
    (by unfold AddressCopy.Safe; decide +kernel) bytes runtime a permits 18 0 rfl l ptr d buf rep

private theorem head {f} (code : HeadCode f) (runtime : Loaded f Wipe.boxPC Wipe.boxBytes)
    (l : Frame.Regs) (same : l 10 = l 8) :
    ∃ mid, RV32Leaf.run f 12 ⟨0x600737ac,l⟩ = some ⟨0x600737c6,mid⟩ ∧
      mid 8 = Wipe.base ∧ Preserved l mid := by
  obtain ⟨mv,box,test,a,b⟩ := code
  rw [run_next mv]
  dsimp only [execute,UInt32.reduceAdd]
  rw [show 11 = 8+3 by decide,RV32Leaf.run_append (BoxCall.call runtime box _) 3,run_next test]
  simp [execute,State.read,State.write,Wipe.called,Op.eval,same]
  rw [run_next a,run_next b]
  simp [RV32Leaf.run,execute,State.read,State.write]
  provePreserved

def Intact (top : UInt32) (d : RV32Memory.Bytes) (caller : Frame.Regs) : Prop :=
  RV32Word.load d (top+12) = caller 1 ∧ RV32Word.load d (top+8) = caller 8 ∧
  RV32Word.load d (top+4) = caller 9 ∧ RV32Word.load d (top+0) = caller 18

theorem run {f} (code : Code f) (runtime : Loaded f Wipe.boxPC Wipe.boxBytes)
    {a : Writable} (permits : Wipe.Permits a) (l caller : Frame.Regs)
    (same : l 10 = l 8) (stack : l 2 = KeygenFrame.sp caller)
    (access : KeygenFrame.Accessible a caller) (apart : KeygenFrame.Separate caller)
    (d : RV32Memory.Bytes) (buf : Buf) (rep : Frame.Represents d buf)
    (intact : Intact (l 2) d caller) (kept : ∀ r : Reg, 19 ≤ r → r ≤ 27 → l r = caller r) :
    ∃ final : Machine, RV32Memory.run f a 335 ⟨⟨0x600737ac,l⟩,d⟩ = some final ∧
      final.cpu.pc = caller 1 &&& 0xfffffffe ∧ final.cpu.regs 10 = Wipe.base ∧
      final.cpu.regs 2 = caller 2 ∧ SpongeReturn.Restored final.cpu.regs caller ∧
      Frame.Represents final.data (copy buf 610 482 18) ∧
      ∀ addr, Wipe.limit ≤ addr → final.data addr = d addr := by
  obtain ⟨mid,entry,ptr,stable⟩ := head code.1 runtime l same
  obtain ⟨last,result,copied,stable',base,represented,above⟩ :=
    copyRun code.2.1 runtime permits mid ptr d buf rep
  have preserve := stable.trans stable'
  have sp := preserve 2 (Or.inl rfl)
  let word := fun off => RV32Word.load result (last 2 + off)
  have old (off : UInt32) (fits : ∀ i : Fin 4, off+i.val.toUInt32 < 16) :
      word off = RV32Word.load d (l 2+off) := by
    unfold word; rw [sp]
    have hi (i : Fin 4) := apart _ (fits i)
    rw [stack]; apply RV32Word.load_congr
    · apply above; simpa only [show (0 : Fin 4).val.toUInt32 = 0 from rfl,UInt32.add_zero] using hi 0
    all_goals apply above; rw [UInt32.add_assoc]; first | exact hi 1 | exact hi 2 | exact hi 3
  have perm : Permits a (last 2) reloads := by
    rw [sp,stack]; exact ⟨trivial,access.1,access.2.1,access.2.2.1,by simpa using access.2.2.2,trivial⟩
  let out := reloads.foldl (update word) last
  have body := validate (regs := last) code.2.2.1 perm result
  change RV32Memory.run f a 5 _ = some ⟨⟨0x60073a04,out⟩,result⟩ at body
  have link : out 1 = caller 1 := (old 12 (by decide)).trans intact.1
  let regs := fun (r : Reg) => if r = 2 then last 2 + 16 else out r
  have ret : RV32Memory.run f a 2 ⟨⟨0x60073a04,out⟩,result⟩ =
      some ⟨⟨caller 1 &&& 0xfffffffe,regs⟩,result⟩ := by
    rw [reg_next _ code.2.2.2.1,reg_next _ code.2.2.2.2]
    have s : out 2 = last 2 := rfl
    simp [RV32Memory.run,execute,State.read,State.write,link,s]
    funext r; by_cases h : r=2 <;> simp [regs,h]
  have first := (RV32Memory.run_append (lift_run entry a d) 316).trans copied
  have tail := (RV32Memory.run_append body 2).trans ret
  have hi (r : Reg) (lo : 19 ≤ r) (up : r ≤ 27) : last r = caller r :=
    (preserve r (.inr (.inr (.inr ⟨by exact Fin.le_trans (by decide : (18 : Reg) ≤ 19) lo,up⟩)))).trans (kept r lo up)
  refine ⟨_,(RV32Memory.run_append first 7).trans tail,rfl,?_,?_,?_,represented,above⟩
  · change 0 + last 8 = _; rwa [UInt32.zero_add]
  · change last 2 + 16 = _
    rw [sp,stack,KeygenFrame.sp,UInt32.add_assoc,show (0xfffffff0 : UInt32)+16=0 by decide,UInt32.add_zero]
  · refine ⟨link,(old 8 (by decide)).trans intact.2.1,(old 4 (by decide)).trans intact.2.2.1,
        (old 0 (by decide)).trans intact.2.2.2,?_⟩
    repeat' constructor
    all_goals exact hi _ (by decide) (by decide)

end LeanKey.Machine.ExtendExit
#print axioms LeanKey.Machine.ExtendExit.copyRun
#print axioms LeanKey.Machine.ExtendExit.run
