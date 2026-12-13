import verification.RV32RhoTable
import verification.RV32RhoPointers

set_option autoImplicit false

namespace LeanKey.Machine.PiDispatch

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory RhoPointers LeanKey.Fast

def Selected (index : Lane) (before after : Reg → UInt32) :=
  after 27 = (rhoF (lane index)).toUInt32 ∧
    ∀ reg, reg ≠ 10 → reg ≠ 11 → reg ≠ 27 → after reg = before reg

theorem run {fetch rom : Fetch} {allowed : Writable} (code : RhoSwitch.Code fetch)
    (cases : RhoCases.Code fetch) (alt : RhoDefault.Code fetch) (table : RhoTable.Table rom)
    (safe : RhoTable.Protected allowed) (index : Lane) (regs : Reg → UInt32) (data : Bytes)
    (current : regs 18 = lane index) (offset : regs 21 = stride index)
    (access : wordAllowed allowed (regs 2 + 20) = true)
    (base : RV32Word.load data (regs 2 + 20) = 0x60074354) :
    ∃ steps live, mappedRun fetch rom allowed steps ⟨⟨0x600635d6, regs⟩, data⟩ =
      some ⟨⟨0x60063660, live⟩, data⟩ ∧ Selected index regs live := by
  by_cases small : index.val < 22
  · let slot : Fin 22 := ⟨index.val, small⟩
    refine ⟨_, _, RhoTable.indexed code cases table safe regs data slot current access base, rfl, ?_⟩
    intro reg first second rot
    simp only [RhoCases.registers, RhoSwitch.jumped, RhoSwitch.temps, first, second, rot, ↓reduceIte]
  have last : ∀ i : Lane, ¬ i.val < 22 → lane i = 23 ∨ lane i = 24 := by decide +kernel
  have ran := RhoTable.fallback rom allowed code alt regs data (by rw [current]; exact last index small)
    (by rw [current]; exact offset)
  refine ⟨_, _, ran, ?_, ?_⟩
  · simp [RhoDefault.registers, current]
  intro reg first second rot
  simp only [RhoDefault.registers, RhoSwitch.temps, first, second, rot, ↓reduceIte]

end LeanKey.Machine.PiDispatch

#print axioms LeanKey.Machine.PiDispatch.run
