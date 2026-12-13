import verification.RV32WholeHead
import LeanNative.Semantics.RV32Block

set_option autoImplicit false
namespace LeanKey.Machine.WholeLate
open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanNative.RV32Block LeanKey.Fast

def indexOps (r : Reg) (off : UInt32) : List Assignment :=
  [⟨r,.reload 116⟩, ⟨10,.reload off⟩, ⟨r,.binary true .add r 10⟩, ⟨10,.reload 120⟩]

def pack : List Assignment :=
  [⟨22,.shift true 8⟩, ⟨11,.binary false .or 22 27⟩, ⟨26,.shift true 16⟩,
   ⟨25,.shift true 24⟩, ⟨8,.binary false .or 25 26⟩, ⟨26,.binary false .or 8 11⟩,
   ⟨9,.shift true 8⟩, ⟨11,.binary false .or 9 20⟩, ⟨10,.shift true 16⟩,
   ⟨25,.reload 116⟩, ⟨18,.reload 112⟩, ⟨18,.binary true .add 18 25⟩,
   ⟨8,.binary false .or 10 11⟩, ⟨10,.reload 120⟩]

def Code (f : Fetch) : Prop :=
  check f 0x600645ca (indexOps 9 108) = true ∧
  fetchInst f 0x600645d2 = some (.branch false 9 10 42) ∧ WholeRead.Code f 5 ∧
  fetchInst f 0x600645fa = some (.jump 4) ∧
  check f 0x600645fe (indexOps 8 104) = true ∧
  fetchInst f 0x60064606 = some (.branch false 8 10 42) ∧ WholeRead.Code f 6 ∧
  fetchInst f 0x6006462e = some (.jump 4) ∧
  check f 0x60064632 pack = true ∧
  fetchInst f 0x60064658 = some (.branch false 18 10 44) ∧ WholeRead.Code f 7

instance (f) : Decidable (Code f) := by unfold Code; infer_instance

def byte (buf : Buf) (block : Fin 5) (i : UInt32) :=
  (inB buf LeafFinal.src 1 false (WholeRead.offset block) i).toUInt32

structure Live (block : Fin 5) (top : UInt32) (buf : Buf) (l : Frame.Regs) : Prop where
  sp : l 2 = top
  region : l 21 = LeafFinal.src.off
  b0 : l 27 = byte buf block 0
  b1 : l 22 = byte buf block 1
  b2 : l 26 = byte buf block 2
  b3 : l 25 = byte buf block 3
  b4 : l 20 = byte buf block 4

structure Slots (block : Fin 5) (top : UInt32) (d : RV32Memory.Bytes) : Prop where
  offset : RV32Word.load d (top+116) = WholeRead.offset block
  len : RV32Word.load d (top+120) = LeafFinal.src.len
  five : RV32Word.load d (top+108) = 5
  six : RV32Word.load d (top+104) = 6
  seven : RV32Word.load d (top+112) = 7

def Access (allowed : Writable) (top : UInt32) : Prop :=
  ∀ off ∈ ([104,108,112,116,120] : List UInt32), wordAllowed allowed (top+off) = true

def prepared (ops : List Assignment) (l : Frame.Regs) (d : RV32Memory.Bytes) :=
  ops.foldl (update (fun off => RV32Word.load d (l 2 + off))) l

def readRegs (i : Fin 8) (l : Frame.Regs) (d : RV32Memory.Bytes) :=
  RegionRead.result l d (WholeRead.pc i + 14) (WholeRead.src i) (WholeRead.src i) (WholeRead.dst i)

private theorem guardRead {f i pc jump} (guard : fetchInst f pc = some (.branch false (WholeRead.src i) 10 jump))
    (next : pc + 4 = WholeRead.pc i) (code : WholeRead.Code f i) (rt : Loaded f Wipe.boxPC Wipe.boxBytes)
    {allowed : Writable} (permits : Wipe.Permits allowed) (block : Fin 5) (l : Frame.Regs)
    {d buf} (rep : Frame.Represents d buf) (region : l 21 = LeafFinal.src.off)
    (index : l (WholeRead.src i) = WholeRead.offset block + i.val.toUInt32) (len : l 10 = LeafFinal.src.len)
    (nz : WholeRead.src i ≠ 0) :
    RV32Memory.run f allowed 16 ⟨⟨pc,l⟩,d⟩ = some ⟨⟨WholeRead.pc i + 36,readRegs i l d⟩,d⟩ ∧
      readRegs i l d (WholeRead.dst i) = byte buf block i.val.toUInt32 := by
  obtain ⟨ran,b⟩ := WholeRead.read code rt permits l rep block region index
  have lt : l (WholeRead.src i) < l 10 := by rw [index,len]; exact WholeRead.inside block i
  refine ⟨?_,b⟩
  rw [reg_next _ guard]
  simpa only [readRegs,execute,State.read,ite_eq_right nz,Fin.isValue,Fin.reduceEq,↓reduceIte,
    lt,decide_true,show (true == false) = false by rfl,Bool.false_eq_true,next] using ran

def registers (l : Frame.Regs) (d : RV32Memory.Bytes) :=
  let five := readRegs 5 (prepared (indexOps 9 108) l d) d
  let six := readRegs 6 (prepared (indexOps 8 104) five d) d
  readRegs 7 (prepared pack six d) d

def low (b : UInt32 → UInt32) := ((b 3 <<< 24) ||| (b 2 <<< 16)) ||| ((b 1 <<< 8) ||| b 0)
def high3 (b : UInt32 → UInt32) := (b 6 <<< 16) ||| ((b 5 <<< 8) ||| b 4)

theorem run {f block top buf l d allowed} (code : Code f) (rt : Loaded f Wipe.boxPC Wipe.boxBytes)
    (permits : Wipe.Permits allowed) (access : Access allowed top) (live : Live block top buf l)
    (slots : Slots block top d) (rep : Frame.Represents d buf) :
    let last := registers l d
    RV32Memory.run f allowed 72 ⟨⟨0x600645ca,l⟩,d⟩ = some ⟨⟨0x60064680,last⟩,d⟩ ∧
      last 26 = low (byte buf block) ∧ last 8 = high3 (byte buf block) ∧ last 10 = byte buf block 7 ∧
      last 2 = top ∧ last 21 = LeafFinal.src.off ∧ last 25 = WholeRead.offset block ∧
      last 19 = l 19 ∧ last 23 = l 23 ∧ last 24 = l 24 := by
  obtain ⟨p5,g5,c5,j5,p6,g6,c6,j6,p7,g7,c7⟩ := code
  let a := prepared (indexOps 9 108) l d
  let b := readRegs 5 a d
  let c := prepared (indexOps 8 104) b d
  let e := readRegs 6 c d
  let h := prepared pack e d
  have a104 := access 104 (.head _)
  have a108 := access 108 (.tail _ (.head _))
  have a112 := access 112 (.tail _ (.tail _ (.head _)))
  have a116 := access 116 (.tail _ (.tail _ (.tail _ (.head _))))
  have a120 := access 120 (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have s5 := validate (regs := l) p5 (by
    rw [live.sp]; exact ⟨a116,a108,trivial,a120,trivial⟩) d
  change RV32Memory.run f allowed 4 _ = some ⟨⟨0x600645d2,a⟩,d⟩ at s5
  obtain ⟨t5,v5⟩ := guardRead g5 (i := 5) rfl c5 rt permits block a rep live.region (by
    change RV32Word.load d (l 2+116) + RV32Word.load d (l 2+108) = _
    rw [live.sp,slots.offset,slots.five]; rfl) (by change RV32Word.load d (l 2+120) = _; rw [live.sp,slots.len]) (by decide)
  have spB : b 2 = top := live.sp
  have s6 := validate (regs := b) p6 (by
    rw [spB]; exact ⟨a116,a104,trivial,a120,trivial⟩) d
  change RV32Memory.run f allowed 4 _ = some ⟨⟨0x60064606,c⟩,d⟩ at s6
  obtain ⟨t6,v6⟩ := guardRead g6 (i := 6) rfl c6 rt permits block c rep live.region (by
    change RV32Word.load d (b 2+116) + RV32Word.load d (b 2+104) = _
    rw [spB,slots.offset,slots.six]; rfl) (by change RV32Word.load d (b 2+120) = _; rw [spB,slots.len]) (by decide)
  have spE : e 2 = top := live.sp
  have s7 := validate (regs := e) p7 (by
    rw [spE]; simp only [pack,Permits,true_and,and_true]
    exact ⟨a116,a112,a120⟩) d
  change RV32Memory.run f allowed 14 _ = some ⟨⟨0x60064658,h⟩,d⟩ at s7
  obtain ⟨t7,v7⟩ := guardRead g7 (i := 7) rfl c7 rt permits block h rep live.region (by
    change RV32Word.load d (e 2+112) + RV32Word.load d (e 2+116) = _
    rw [spE,slots.seven,slots.offset,UInt32.add_comm]; rfl) (by change RV32Word.load d (e 2+120) = _; rw [spE,slots.len]) (by decide)
  have jump5 : RV32Memory.run f allowed 1 ⟨⟨0x600645fa,b⟩,d⟩ = some ⟨⟨0x600645fe,b⟩,d⟩ := by
    rw [reg_next _ j5]; rfl
  have jump6 : RV32Memory.run f allowed 1 ⟨⟨0x6006462e,e⟩,d⟩ = some ⟨⟨0x60064632,e⟩,d⟩ := by
    rw [reg_next _ j6]; rfl
  refine ⟨?_,?_,?_,v7,live.sp,live.region,?_,rfl,rfl,rfl⟩
  · exact (run_append s5 _).trans ((run_append t5 _).trans ((run_append jump5 _).trans
      ((run_append s6 _).trans ((run_append t6 _).trans ((run_append jump6 _).trans ((run_append s7 _).trans t7))))))
  · change ((l 25 <<< 24 ||| l 26 <<< 16) ||| (l 22 <<< 8 ||| l 27)) = _
    rw [live.b3,live.b2,live.b1,live.b0]; rfl
  · change (e 10 <<< 16 ||| (b 9 <<< 8 ||| l 20)) = _
    change b 9 = byte buf block 5 at v5
    change e 10 = byte buf block 6 at v6
    rw [v5,v6,live.b4]; rfl
  · change RV32Word.load d (e 2+116) = _
    rw [spE,slots.offset]

end LeanKey.Machine.WholeLate
#print axioms LeanKey.Machine.WholeLate.run
