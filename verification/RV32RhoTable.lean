import verification.RV32RhoSwitch
import verification.RV32RhoCases
import verification.RV32RhoDefault

set_option autoImplicit false

namespace LeanKey.Machine.RhoTable

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory RhoSwitch

def Table (rom : Fetch) : Prop := ∀ i : Fin 22,
  readOnlyWord rom (fun _ => false) (address i.val.toUInt32) = some (RhoCases.target i)

instance (rom : Fetch) : Decidable (Table rom) := by unfold Table; infer_instance

def Protected (allowed : Writable) : Prop := ∀ i : Fin 22,
  wordAllowed (fun pos => !allowed pos) (address i.val.toUInt32) = true

instance (allowed : Writable) : Decidable (Protected allowed) := by unfold Protected; infer_instance

theorem read {rom : Fetch} {allowed : Writable} (table : Table rom) (safe : Protected allowed)
    (i : Fin 22) : readOnlyWord rom allowed (address i.val.toUInt32) = some (RhoCases.target i) := by
  have align : ∀ j : Fin 22, wordAllowed (fun _ => true) (address j.val.toUInt32) = true := by
    decide +kernel
  simpa [readOnlyWord, safe i, align i] using table i

theorem indexed {fetch rom : Fetch} {allowed : Writable} (code : RhoSwitch.Code fetch)
    (cases : RhoCases.Code fetch) (table : Table rom) (safe : Protected allowed)
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) (i : Fin 22)
    (lane : regs 18 = (i.val + 1).toUInt32)
    (access : wordAllowed allowed (regs 2 + 20) = true)
    (base : RV32Word.load data (regs 2 + 20) = 0x60074354) :
    mappedRun fetch rom allowed (3 + (3 + (3 + RhoCases.steps i))) ⟨⟨0x600635d6, regs⟩, data⟩ =
      some ⟨⟨0x60063660, RhoCases.registers (jumped regs (RhoCases.target i)) i⟩, data⟩ := by
  have facts : ∀ j : Fin 22, (j.val + 1).toUInt32 + 0xffffffff = j.val.toUInt32 ∧
      ¬ 21 < j.val.toUInt32 ∧ RhoCases.target j &&& 0xfffffffe = RhoCases.target j := by
    decide +kernel
  obtain ⟨index, bound, aligned⟩ := facts i
  have test := branch code allowed regs data i.val.toUInt32 (by rw [lane, index])
  rw [ite_eq_right bound] at test
  rw [mapped_append (lift_mapped test rom),
    mapped_append (lift_mapped (lookup code allowed regs data _ access base) rom),
    mapped_append (jump code allowed regs data _ _ (read table safe i) aligned)]
  exact lift_mapped (RhoCases.run i cases allowed _ data rfl) rom

theorem fallback {fetch : Fetch} (rom : Fetch) (allowed : Writable) (code : RhoSwitch.Code fetch)
    (alt : RhoDefault.Code fetch) (regs : Reg → UInt32) (data : RV32Memory.Bytes)
    (last : regs 18 = 23 ∨ regs 18 = 24) (offset : regs 21 = 8 * (regs 18 - 1)) :
    mappedRun fetch rom allowed (3 + (if regs 18 = 23 then 3 else 5)) ⟨⟨0x600635d6, regs⟩, data⟩ =
      some ⟨⟨0x60063660, RhoDefault.registers (temps regs (regs 18 - 1) 21) (regs 18)⟩, data⟩ := by
  have facts : regs 18 + 0xffffffff = regs 18 - 1 ∧ 21 < regs 18 - 1 := by
    rcases last with left | right <;> simp [*]
  have test := branch code allowed regs data _ facts.1
  rw [ite_eq_left facts.2] at test
  rw [mapped_append (lift_mapped test rom)]
  exact lift_mapped (RhoDefault.run alt allowed _ data _ last (by simpa [temps] using offset)) rom

end LeanKey.Machine.RhoTable

#print axioms LeanKey.Machine.RhoTable.read
#print axioms LeanKey.Machine.RhoTable.indexed
#print axioms LeanKey.Machine.RhoTable.fallback
