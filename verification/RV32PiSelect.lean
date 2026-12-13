import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanKey.Machine.PiSelect

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) :=
  fetchInst fetch 0x60063900 = some (.equality true false 13 0 4) ∧
  fetchInst fetch 0x60063902 = some (.compact .add 10 0 11) ∧
  fetchInst fetch 0x60063904 = some (.compact .add 18 0 25) ∧
  fetchInst fetch 0x60063906 = some (.equality false false 13 0 0xfffff55e) ∧
  fetchInst fetch 0x6006390a = some (.compact .add 11 0 12) ∧
  fetchInst fetch 0x6006390c = some (.jal 0 0xfffff558)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def registers (regs : Reg → UInt32) (reg : Reg) :=
  if reg = 18 then regs 25 else if regs 13 = 0 then
    if reg = 10 then regs 11 else if reg = 11 then regs 12 else regs reg
  else regs reg

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable) (regs : Reg → UInt32)
    (data : Bytes) :
    RV32Memory.run fetch allowed (if regs 13 = 0 then 6 else 3) ⟨⟨0x60063900, regs⟩, data⟩ =
      some ⟨⟨0x60062e64, registers regs⟩, data⟩ := by
  obtain ⟨test, lo, save, branch, hi, jump⟩ := code
  split
  · rename_i zero
    rw [reg_next _ test]
    simp [execute, State.read, zero]
    rw [reg_next _ lo, reg_next _ save, reg_next _ branch]
    simp [execute, State.read, State.write, Op.eval, zero]
    rw [reg_next _ hi, reg_next _ jump]
    simp [RV32Memory.run, execute, State.read, State.write, Op.eval]
    funext reg
    by_cases first : reg = 10 <;> by_cases second : reg = 11 <;> by_cases saved : reg = 18 <;>
      simp_all [registers]
  · rename_i nonzero
    rw [reg_next _ test]
    simp [execute, State.read, nonzero]
    rw [reg_next _ save, reg_next _ branch]
    simp [RV32Memory.run, execute, State.read, State.write, Op.eval, nonzero]
    funext reg
    by_cases saved : reg = 18 <;> simp [registers, nonzero, saved]

end LeanKey.Machine.PiSelect

#print axioms LeanKey.Machine.PiSelect.run
