import verification.RV32WotsLoad

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanKey.Machine.WotsPointers

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def pc (i : Fin 7) := 0x60066328 + 38 * i.val.toUInt32
def pointer (i : Fin 7) := WotsLoad.sourceReg ⟨9 + i.val, by omega⟩
def delta (i : Fin 7) := i.val.toUInt32 - 16
def dst (i : Fin 7) := 750 + i.val.toUInt32

def Code (fetch : Fetch) (i : Fin 7) : Prop :=
  fetchInst fetch (pc i) = some (.immediate (pointer i) 9 (delta i)) ∧
  CopyBlock.Call fetch (pc i + 4) ∧
  fetchInst fetch (pc i + 16) = some (.compact .add (pointer i) (pointer i) 18) ∧
  WotsLoad.Tail fetch (pc i + 18) (pointer i) (dst i)

instance (fetch i) : Decidable (Code fetch i) := by unfold Code; infer_instance

def address (i : Fin 7) (live : Reg → UInt32) := live 9 + delta i + live 18

def registers (i : Fin 7) (live : Reg → UInt32) (byte : UInt8) (r : Reg) :=
  if r = pointer i then address i live else WotsLoad.result live (pc i + 34) byte r

private theorem blockRun {fetch : Fetch} {p d out : UInt32} {k : Reg}
    (offset : fetchInst fetch p = some (.immediate k 9 d)) (box : CopyBlock.Call fetch (p + 4))
    (add : fetchInst fetch (p + 16) = some (.compact .add k k 18))
    (tail : WotsLoad.Tail fetch (p + 18) k out)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (allowed : Writable)
    (live : Reg → UInt32) (data : Bytes) (nz : k ≠ 0) (n1 : k ≠ 1) (n8 : k ≠ 8)
    (n10 : k ≠ 10) (n11 : k ≠ 11) (n18 : (18 : Reg) ≠ k)
    (read : allowed (live 9 + d + live 18) = true) (write : allowed (live 18 + out) = true) :
    let addr := live 9 + d + live 18
    RV32Memory.run fetch allowed 20 ⟨⟨p, live⟩, data⟩ =
      some ⟨⟨p + 38, fun r => if r = k then addr else WotsLoad.result live (p + 34) (data addr) r⟩,
        put data (live 18 + out) (data addr)⟩ := by
  let shifted := fun r : Reg => if r = k then live 9 + d else live r
  let mid := fun r : Reg => if r = k then (live 9 + d + live 18) else Wipe.called live (p + 16) r
  dsimp only
  rw [reg_next _ offset]
  have first : execute ⟨p, live⟩ (.immediate (k) 9 (d)) = ⟨p + 4, shifted⟩ := by
    simp [execute, State.read, State.write]
    funext r
    by_cases h : r = k <;> simp [shifted, h, nz]
  rw [first, show 19 = 8 + 11 by decide, RV32Memory.run_append (lift_run (BoxCall.call runtime box shifted) allowed data) 11]
  simp only [UInt32.add_assoc, UInt32.reduceAdd]
  rw [reg_next _ add]
  have second : execute ⟨p + 16, Wipe.called shifted (p + 16)⟩
      (.compact .add (k) (k) 18) = ⟨p + 18, mid⟩ := by
    simp [execute, Op.eval, State.read, State.write, Wipe.called, shifted, nz, n1, n10, n11, n18, UInt32.add_assoc]
    funext r
    by_cases h : r = k
    · subst r; simp [mid, nz, UInt32.add_assoc]
    · simp [mid, Wipe.called, h]
  rw [second, WotsLoad.tailRun tail runtime allowed mid data nz (by simpa [mid] using read)
    (by simpa [mid, n18, Wipe.called] using write)]
  simp [mid, n18, Wipe.called, UInt32.add_assoc]
  funext r
  by_cases h : r = k
  · subst r; simp [WotsLoad.result, Wipe.called, n8, n1, n10, n11]
  · simp (config := { contextual := true }) [WotsLoad.result, Wipe.called, h]

theorem run {fetch i} (code : Code fetch i) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (live : Reg → UInt32) (data : Bytes)
    (read : allowed (address i live) = true) (write : allowed (live 18 + dst i) = true) :
    let byte := data (address i live)
    RV32Memory.run fetch allowed 20 ⟨⟨pc i, live⟩, data⟩ =
      some ⟨⟨pc i + 38, registers i live byte⟩, put data (live 18 + dst i) byte⟩ := by
  obtain ⟨offset, box, add, tail⟩ := code
  have disjoint : ∀ j : Fin 7, pointer j ≠ 0 ∧ pointer j ≠ 1 ∧ pointer j ≠ 8 ∧
      pointer j ≠ 10 ∧ pointer j ≠ 11 ∧ (18 : Reg) ≠ pointer j := by decide +kernel
  obtain ⟨nz, n1, n8, n10, n11, n18⟩ := disjoint i
  exact blockRun offset box add tail runtime allowed live data nz n1 n8 n10 n11 n18 read write

def FinalCode (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60066432 = some (.addi 9 (0 - 9)) ∧ CopyBlock.Call fetch 0x60066434 ∧
  fetchInst fetch 0x60066440 = some (.alu .add 23 18 9) ∧ WotsLoad.Tail fetch 0x60066444 23 757

instance (fetch) : Decidable (FinalCode fetch) := by unfold FinalCode; infer_instance

def finalAddress (live : Reg → UInt32) := live 18 + (live 9 - 9)

def finalRegisters (live : Reg → UInt32) (byte : UInt8) (r : Reg) :=
  if r = 9 then live 9 - 9 else if r = 23 then finalAddress live
  else WotsLoad.result live 0x60066454 byte r

theorem finalRun {fetch} (code : FinalCode fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (live : Reg → UInt32) (data : Bytes)
    (read : allowed (finalAddress live) = true) (write : allowed (live 18 + 757) = true) :
    let byte := data (finalAddress live)
    RV32Memory.run fetch allowed 20 ⟨⟨0x60066432, live⟩, data⟩ =
      some ⟨⟨0x60066458, finalRegisters live byte⟩, put data (live 18 + 757) byte⟩ := by
  obtain ⟨offset, box, add, tail⟩ := code
  let shifted := fun r : Reg => if r = 9 then live 9 - 9 else live r
  let mid := fun r : Reg => if r = 23 then finalAddress live else Wipe.called shifted 0x60066440 r
  dsimp only
  rw [reg_next _ offset]
  have first : execute ⟨0x60066432, live⟩ (.addi 9 (0 - 9)) = ⟨0x60066434, shifted⟩ := by
    simp [execute, State.read, State.write]
    funext r
    by_cases h : r = 9 <;> simp [shifted, UInt32.sub_eq_add_neg, h]
  rw [first, show 19 = 8 + 11 by decide, RV32Memory.run_append (lift_run (BoxCall.call runtime box shifted) allowed data) 11,
    reg_next _ add]
  have second : execute ⟨0x60066440, Wipe.called shifted 0x60066440⟩ (.alu .add 23 18 9) =
      ⟨0x60066444, mid⟩ := by
    simp [execute, State.read, State.write, Op.eval, Wipe.called, shifted]
    funext r
    by_cases h : r = 23 <;> simp [mid, finalAddress, shifted, Wipe.called, h]
  simp only [UInt32.reduceAdd]
  rw [second, WotsLoad.tailRun tail runtime allowed mid data (by decide)
    (by exact read) (by exact write)]
  change some (⟨⟨0x60066458, WotsLoad.result mid 0x60066454 (data (finalAddress live))⟩, _⟩ : Machine) = _
  congr 3
  funext r
  by_cases a : r = 9
  · subst r; rfl
  by_cases b : r = 23
  · subst r; rfl
  simp (config := { contextual := true }) [finalRegisters, WotsLoad.result, mid, Wipe.called, shifted, a, b]


end LeanKey.Machine.WotsPointers

#print axioms LeanKey.Machine.WotsPointers.run
#print axioms LeanKey.Machine.WotsPointers.finalRun
