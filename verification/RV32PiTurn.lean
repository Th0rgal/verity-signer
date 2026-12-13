import verification.RV32PiPacked
import verification.RV32PiAllRotations
import verification.RV32PiSelect
import verification.RV32PiSave

set_option autoImplicit false

namespace LeanKey.Machine.PiTurn

open LeanNative LeanNative.RV32Leaf RoundsStack RhoPointers LeanKey.Fast LaneXor

theorem select (live : Frame.Regs) (index : Lane) (amount : live 27 = (rhoF (lane index)).toUInt32)
    (flag : live 13 = (live 27 <<< 26) >>> 31) (copy : live 10 = live 12) :
    let chosen := PiSelect.registers live
    pair (PiRotate.half (chosen 10) (chosen 11) (chosen 27))
        (PiRotate.half (chosen 11) (chosen 10) (chosen 27)) =
      rotF (pair (live 11) (live 12)) (rhoF (lane index)) := by
  have kept : PiSelect.registers live 27 = live 27 := by simp [PiSelect.registers]
  dsimp only
  rw [kept, amount]
  have lo : PiSelect.registers live 10 = (if live 13 = 0 then live 11 else live 12) := by
    simp [PiSelect.registers, copy]
  have hi : PiSelect.registers live 11 = (if live 13 = 0 then live 12 else live 11) := by
    simp [PiSelect.registers]
  rw [lo, hi, flag, amount]
  exact PiAllRotations.rotate index (live 11) (live 12)

theorem advanceData {fetch : Fetch} (branch : PiSelect.Code fetch) (code : PiRotate.Code fetch)
    {allowed : RV32Memory.Writable} {regs : Frame.Regs} (stack : Stack allowed regs)
    {index : Lane} {buf : Buf} {mid : RV32Memory.Machine} (ready : PiPacked.Ready (sp regs) index buf mid) :
    ∃ steps final, RV32Memory.run fetch allowed steps mid = some final ∧ final.data = mid.data ∧
      PiSave.Ready (sp regs) index buf final := by
  obtain ⟨pc, top, step, leftEq, twice, dst, amount, flag, copy, laneValue, slots, saved, savedNext, rep⟩ := ready
  let chosen := PiSelect.registers mid.cpu.regs
  have spEq : chosen 2 = sp regs := by simp [chosen, PiSelect.registers, top]
  have indexEq : chosen 24 = piDst (lane index) := by simp [chosen, PiSelect.registers, dst]
  have first := PiSelect.run branch allowed mid.cpu.regs mid.data
  rw [← pc] at first
  have second := PiRotate.run code chosen mid.data (allowed := allowed)
    (by rw [spEq]; exact stack.words 94)
  obtain ⟨kept, prev, strideEq, twiceEq, base, ptr, lo, hi, bytes⟩ := PiRotate.output chosen mid.data
  rw [spEq, slots.2.2.2] at base ptr
  rw [indexEq] at ptr
  have rotated := select mid.cpu.regs index amount flag copy
  rw [laneValue] at rotated
  refine ⟨_, _, (RV32Memory.run_append first 18).trans second, rfl, rfl, kept.trans spEq, prev.trans ?_,
    strideEq.trans ?_, base, twiceEq.trans ?_, slots, saved, savedNext, rep, ptr,
    (congrArg₂ pair lo hi).trans rotated, bytes⟩
  · exact leftEq
  · simp [chosen, PiSelect.registers, step]
  · simp [chosen, PiSelect.registers, twice]

theorem advance {fetch : Fetch} (branch : PiSelect.Code fetch) (code : PiRotate.Code fetch)
    {allowed : RV32Memory.Writable} {regs : Frame.Regs} (stack : Stack allowed regs)
    {index : Lane} {buf : Buf} {mid : RV32Memory.Machine} (ready : PiPacked.Ready (sp regs) index buf mid) :
    ∃ steps final, RV32Memory.run fetch allowed steps mid = some final ∧
      PiSave.Ready (sp regs) index buf final := by
  obtain ⟨steps, final, ran, _, result⟩ := advanceData branch code stack ready
  exact ⟨steps, final, ran, result⟩

end LeanKey.Machine.PiTurn

#print axioms LeanKey.Machine.PiTurn.select
#print axioms LeanKey.Machine.PiTurn.advance

#print axioms LeanKey.Machine.PiTurn.advanceData
