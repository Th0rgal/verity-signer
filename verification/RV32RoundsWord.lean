import verification.RV32RoundsRead
import verification.RV32PackedWord

set_option autoImplicit false

namespace LeanKey.Machine.RoundsWord

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) (pc off slot : UInt32) : Prop :=
  RoundsRead.Site fetch pc 8 off ∧ RoundsRead.Site fetch (pc + 16) 10 (off + 1) ∧
  fetchInst fetch (pc + 32) = some (.cshift true 10 8) ∧
  fetchInst fetch (pc + 34) = some (.compact .or 8 8 10) ∧
  RoundsRead.Site fetch (pc + 36) 10 (off + 2) ∧
  fetchInst fetch (pc + 52) = some (.slli 9 10 16) ∧
  RoundsRead.Site fetch (pc + 56) 10 (off + 3) ∧
  fetchInst fetch (pc + 72) = some (.cshift true 10 24) ∧
  fetchInst fetch (pc + 74) = some (.compact .or 10 10 9) ∧
  fetchInst fetch (pc + 76) = some (.compact .or 10 10 8) ∧
  fetchInst fetch (pc + 78) = none ∧ storeAt fetch (pc + 78) = none ∧
  stackAt fetch (pc + 78) = none ∧ loadAt fetch (pc + 78) = none ∧
  wordAt fetch (pc + 78) = some ⟨true, 2, 10, slot⟩

instance (fetch : Fetch) (pc off slot : UInt32) : Decidable (Code fetch pc off slot) := by
  unfold Code
  infer_instance

def registers (regs : Reg → UInt32) (data : RV32Memory.Bytes) (pc off : UInt32) (r : Reg) : UInt32 :=
  let addr := Wipe.base + off
  if r = 8 then (data addr).toUInt32 ||| ((data (addr + 1)).toUInt32 <<< 8) else
  if r = 9 then (data (addr + 2)).toUInt32 <<< 16 else
  if r = 10 then RV32Word.load data addr else Wipe.called regs (pc + 68) r

private theorem packed (data : RV32Memory.Bytes) (addr : UInt32) :
    ((data (addr + 3)).toUInt32 <<< 24 ||| (data (addr + 2)).toUInt32 <<< 16) |||
      ((data addr).toUInt32 ||| (data (addr + 1)).toUInt32 <<< 8) = RV32Word.load data addr := by
  rw [UInt32.or_comm ((data (addr + 3)).toUInt32 <<< 24)]
  exact (PackedWord.low _ _ _ _).symm

local macro "advancePC" : tactic =>
  `(tactic| simp [UInt32.add_assoc, execute, Op.eval, State.read, State.write])

set_option maxHeartbeats 1200000 in
theorem run {fetch : Fetch} {pc off slot : UInt32} (code : Code fetch pc off slot)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (allowed : Writable)
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) (base : regs 24 = Wipe.base)
    (access : wordAllowed allowed (regs 2 + slot) = true)
    (readable : ∀ i : Fin 4, allowed (Wipe.base + (off + UInt32.ofNat i.val)) = true) :
    RV32Memory.run fetch allowed 43 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 82, registers regs data pc off⟩,
        RV32Word.store data (regs 2 + slot) (RV32Word.load data (Wipe.base + off))⟩ := by
  obtain ⟨s0, s1, sh8, or8, s2, sh16, s3, sh24, or16, orLow, nr, ns, nt, nl, sw⟩ := code
  have first := RoundsRead.one s0 runtime allowed regs data base (by simpa using readable 0)
  rw [RV32Memory.run_append first 34]
  rw [RV32Memory.run_append (RoundsRead.one s1 runtime allowed _ data (by exact base)
    (readable 1)) 25]
  advancePC
  rw [reg_next (state := ⟨⟨pc + 32, _⟩, data⟩) (fuel := 24) _ sh8]
  advancePC
  rw [reg_next (state := ⟨⟨pc + 34, _⟩, data⟩) (fuel := 23) _ or8]
  advancePC
  rw [RV32Memory.run_append (RoundsRead.one s2 runtime allowed _ data (by exact base)
    (readable 2)) 14]
  advancePC
  rw [reg_next (state := ⟨⟨pc + 52, _⟩, data⟩) (fuel := 13) _ sh16]
  advancePC
  rw [RV32Memory.run_append (RoundsRead.one s3 runtime allowed _ data (by exact base)
    (readable 3)) 4]
  advancePC
  rw [reg_next (state := ⟨⟨pc + 72, _⟩, data⟩) (fuel := 3) _ sh24]
  advancePC
  rw [reg_next (state := ⟨⟨pc + 74, _⟩, data⟩) (fuel := 2) _ or16]
  advancePC
  rw [reg_next (state := ⟨⟨pc + 76, _⟩, data⟩) (fuel := 1) _ orLow]
  advancePC
  rw [word_next (state := ⟨⟨pc + 78, _⟩, data⟩) (fuel := 0) ⟨true, 2, 10, slot⟩
    nr ns nt nl sw (by exact access)]
  simp [RV32Memory.run, wordExec, WordOp.address, State.read, RoundsRead.readRegs, Wipe.called,
    UInt32.add_assoc]
  have word := packed data (Wipe.base + off)
  simp only [UInt32.add_assoc] at word
  change ((data (Wipe.base + (off + 3))).toUInt32 <<< UInt32.ofNat (24 : Fin 32).val |||
    (data (Wipe.base + (off + 2))).toUInt32 <<< UInt32.ofNat (16 : Fin 32).val) |||
    ((data (Wipe.base + off)).toUInt32 |||
      (data (Wipe.base + (off + 1))).toUInt32 <<< UInt32.ofNat (8 : Fin 32).val) = _ at word
  rw [word]
  refine ⟨?_, rfl⟩
  funext r
  by_cases z : r = 0
  · subst r; rfl
  by_cases a : r = 8
  · subst r; simp [registers, UInt32.add_assoc]; rfl
  by_cases b : r = 9
  · subst r; simp [registers, UInt32.add_assoc]; rfl
  by_cases c : r = 10
  · subst r; rfl
  by_cases d : r = 11
  · subst r; rfl
  by_cases e : r = 1
  · subst r; rfl
  simp [registers, Wipe.called, z, a, b, c, d, e]

end LeanKey.Machine.RoundsWord

#print axioms LeanKey.Machine.RoundsWord.run
