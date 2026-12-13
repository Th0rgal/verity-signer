import verification.RV32WotsWindow
import verification.RV32LeafCopyBlock

set_option autoImplicit false

namespace LeanKey.Machine.WotsBackRegs

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def pc (n : Nat) := (0x600665cc : UInt32) + (32 * n).toUInt32

def Code (fetch : Fetch) (i : Fin 7) :=
  LeafCopy.Block fetch (pc i.val) 18 (WotsPointers.pointer i) 8 (740 + (10 + i.val.toUInt32)) 0

instance (f i) : Decidable (Code f i) := by unfold Code; infer_instance

def LastCode (fetch : Fetch) : Prop :=
  CopyBlock.Call fetch 0x600666ac ∧ fetchInst fetch 0x600666b8 = none ∧
  storeAt fetch 0x600666b8 = none ∧ stackAt fetch 0x600666b8 = none ∧
  loadAt fetch 0x600666b8 = some ⟨18, 8, 757⟩ ∧ CopyBlock.Call fetch 0x600666bc ∧
  fetchInst fetch 0x600666c8 = some (.immediate 19 20 1) ∧
  fetchInst fetch 0x600666cc = some (.immediate 10 0 36) ∧
  fetchInst fetch 0x600666d0 = none ∧ storeAt fetch 0x600666d0 = some ⟨23, 8, 0⟩ ∧
  fetchInst fetch 0x600666d4 = some (.equality false false 19 10 36)

instance (f) : Decidable (LastCode f) := by unfold LastCode; infer_instance

theorem lastRun {fetch : Fetch} (code : LastCode fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (live : Frame.Regs) (data : RV32Memory.Bytes) (base : live 18 = Wipe.base) (index : live 20 = 0)
    (ptr : live 23 = Wipe.base + 3257) :
    ∃ last, RV32Memory.run fetch Frame.sampleRam 21 ⟨⟨0x600666ac, live⟩, data⟩ =
      some ⟨⟨0x600666f8, last⟩, put data (Wipe.base + 3257) (data (Wipe.base + 757))⟩ ∧
      last 19 = 1 ∧ last 20 = 0 ∧ last 18 = Wipe.base ∧ last 2 = live 2 := by
  obtain ⟨first, nr, ns, nt, lb, second, inc, size, nr', sb, branch⟩ := code
  rw [show 21 = 8 + 13 by decide, RV32Memory.run_append (lift_run (BoxCall.call runtime first live) _ data) 13,
    load_next _ nr ns nt lb (by change Frame.sampleRam (live 18 + 757) = true; rw [base]; decide)]
  change ∃ _, RV32Memory.run fetch Frame.sampleRam (8 + 4) ⟨⟨0x600666bc, _⟩, data⟩ = _ ∧ _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime second _) _ data) 4,
    reg_next _ inc, reg_next _ size, store_next _ nr' sb (by change Frame.sampleRam (live 23 + 0) = true; rw [ptr]; decide),
    reg_next _ branch]
  let last : Frame.Regs := fun r => if r = 10 then 36 else if r = 19 then 1
    else LeafCopy.registers live 0x600666c8 8 (data (Wipe.base + 757)) r
  refine ⟨last, ?_, rfl, index, base, rfl⟩
  simp only [RV32Memory.run, execute, write, UInt32.reduceAdd, State.write, Fin.isValue, ne_eq, State.read,
    Fin.reduceEq, ↓reduceIte, Wipe.called, not_false_eq_true, and_false, index, UInt32.zero_add, Load.address, base,
    Store.address, ptr, UInt32.add_zero, and_self, UInt8.toUInt8_toUInt32, show (1 : UInt32) ≠ 36 from by decide,
    decide_false, show (false == false) = true from rfl, Option.some.injEq, Machine.mk.injEq,
    State.mk.injEq, true_and, and_true]
  funext r
  by_cases h : r = 0
  · subst r; rfl
  by_cases tmp : r = 8
  · subst r; rfl
  simp (config := { contextual := true }) [last, LeafCopy.registers, Wipe.called, h, tmp]

private theorem layout : ∀ i : Fin 7, let j := 10 + i.val.toUInt32
    pc i.val + 32 = pc (i.val + 1) ∧ LeafCopy.Stable (WotsPointers.pointer i) ∧
    WotsPointers.pointer i ≠ 8 ∧ j < 18 ∧ (740 + j).toNat < arena ∧ (3240 + j).toNat < arena ∧
    Frame.sampleRam (Wipe.base + (740 + j)) = true ∧ Frame.sampleRam (Wipe.base + (3240 + j)) = true ∧
    Wipe.base + (3240 + j) < Wipe.limit ∧ 3250 + i.val.toUInt32 = 3240 + j ∧
    j + 1 = 10 + (i.val + 1).toUInt32 := by unfold LeafCopy.Stable; decide +kernel

private theorem loop {fetch : Fetch} (code : ∀ i, Code fetch i) (lastCode : LastCode fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (left n : Nat) (count : n + left = 7)
    (live : Frame.Regs) (ptrs : WotsWindow.Pointers live 7) (base : live 18 = Wipe.base)
    (index : live 20 = 0) (ptr : live 23 = Wipe.base + 3257) (data : RV32Memory.Bytes)
    (buf : Buf) (rep : Frame.Represents data buf) :
    ∃ last mem, RV32Memory.run fetch Frame.sampleRam (18 * left + 21) ⟨⟨pc n, live⟩, data⟩ =
      some ⟨⟨0x600666f8, last⟩, mem⟩ ∧ last 19 = 1 ∧ last 20 = 0 ∧ last 18 = Wipe.base ∧
      last 2 = live 2 ∧ Frame.Represents mem (copyLoop buf 740 3240 18 (10 + n.toUInt32)) ∧
      ∀ addr, Wipe.limit ≤ addr → mem addr = data addr := by
  induction left generalizing n live data buf with
  | zero =>
    simp only [Nat.add_zero] at count
    subst n
    obtain ⟨last, ran, h19, h20, h18, sp⟩ := lastRun lastCode runtime live data base index ptr
    have byte := rep (757 : UInt32).toNat (by decide)
    rw [← _root_.Spec.Fast.load_at buf 757 (by decide)] at byte
    refine ⟨_, _, ran, h19, h20, h18, sp, ?_, ?_⟩
    · rw [copyLoop, dite_eq_left (by decide), copyLoop, dite_eq_right (by decide)]
      rw [show data (Wipe.base + 757) = load buf 757 from byte]
      exact Frame.store_byte rep 3257 _ (by decide)
    · intro addr hi
      exact ite_eq_right (Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le (by decide) hi)))
  | succ left ih =>
    let i : Fin 7 := ⟨n, by omega⟩
    let j := 10 + n.toUInt32
    obtain ⟨next, stable, apart, more, src, dst, read, write, below, dest, inc⟩ := layout i
    have destReg := (ptrs i i.isLt).trans (congrArg (Wipe.base + ·) dest)
    have step := LeafCopy.blockRun (code i) runtime Frame.sampleRam live data
      (by unfold LeafCopy.Stable; decide) stable (by unfold LeafCopy.Stable; decide) apart
      (by rw [base]; exact read) (by rw [destReg, UInt32.add_zero]; exact write)
    dsimp only at step
    rw [base, destReg, UInt32.add_zero, next] at step
    have byte := rep _ src
    rw [UInt32.ofNat_toNat, ← _root_.Spec.Fast.load_at _ _ src] at byte
    rw [byte] at step
    let mid := LeafCopy.registers live (pc n + 28) 8 (load buf (740 + j))
    let mem := put data (Wipe.base + (3240 + j)) (load buf (740 + j))
    have kept : WotsWindow.Pointers mid 7 := by
      intro k hk
      obtain ⟨_, ⟨_, ra, a0, a1⟩, tmp, _⟩ := layout k
      simpa only [mid, LeafCopy.registers, Wipe.called, ite_eq_right ra, ite_eq_right a0,
        ite_eq_right a1, ite_eq_right tmp] using ptrs k hk
    obtain ⟨last, out, tail, h19, h20, h18, sp, represented, above⟩ :=
      ih (n + 1) (by omega) mid kept base index ptr mem _ (Frame.store_byte rep _ _ dst)
    refine ⟨last, out, ?_, h19, h20, h18, sp, ?_, ?_⟩
    · rw [show 18 * (left + 1) + 21 = 18 + (18 * left + 21) by omega]
      exact (RV32Memory.run_append step _).trans tail
    · rw [copyLoop, dite_eq_left more, inc]
      exact represented
    · intro addr hi
      exact (above addr hi).trans (ite_eq_right (Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le below hi))))

theorem run {fetch : Fetch} (code : ∀ i, Code fetch i) (lastCode : LastCode fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (live : Frame.Regs)
    (ptrs : WotsWindow.Pointers live 7) (base : live 18 = Wipe.base) (index : live 20 = 0)
    (ptr : live 23 = Wipe.base + 3257) (data : RV32Memory.Bytes) (buf : Buf) (rep : Frame.Represents data buf) :
    ∃ last mem, RV32Memory.run fetch Frame.sampleRam 147 ⟨⟨0x600665cc, live⟩, data⟩ =
      some ⟨⟨0x600666f8, last⟩, mem⟩ ∧ last 19 = 1 ∧ last 20 = 0 ∧ last 18 = Wipe.base ∧
      last 2 = live 2 ∧ Frame.Represents mem (copyLoop buf 740 3240 18 10) ∧
      ∀ addr, Wipe.limit ≤ addr → mem addr = data addr :=
  loop code lastCode runtime 7 0 rfl live ptrs base index ptr data buf rep

end LeanKey.Machine.WotsBackRegs

#print axioms LeanKey.Machine.WotsBackRegs.lastRun
#print axioms LeanKey.Machine.WotsBackRegs.run
