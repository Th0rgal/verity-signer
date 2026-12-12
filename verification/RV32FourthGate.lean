import verification.RV32Frame

set_option autoImplicit false

namespace LeanKey.Machine.FourthGate

open LeanNative LeanNative.RV32Leaf

def Code (fetch : Fetch) (pc : UInt32) : Prop :=
  (pc = 0x60064282 ∨ pc = 0x600643a0) ∧
  fetchInst fetch pc = some (.alu .add 18 20 25) ∧
  fetchInst fetch (pc + 4) = some (if pc = 0x60064282 then .branch true 18 22 0x122
    else .branch false 18 22 0xfffffee6)

instance (fetch : Fetch) (pc : UInt32) : Decidable (Code fetch pc) := by
  unfold Code
  infer_instance

def registers (regs : Frame.Regs) : Frame.Regs := fun reg =>
  if reg = 18 then regs 20 + regs 25 else regs reg

theorem run {fetch : Fetch} {pc : UInt32} (code : Code fetch pc)
    (allowed : RV32Memory.Writable) (regs : Frame.Regs) (data : RV32Memory.Bytes) :
    RV32Memory.run fetch allowed 2 ⟨⟨pc, regs⟩, data⟩ = some
      ⟨⟨if regs 20 + regs 25 < regs 22 then 0x600643a8 else 0x6006428a, registers regs⟩, data⟩ := by
  obtain ⟨entry, add, branch⟩ := code
  rw [RV32Memory.reg_next _ add, RV32Memory.reg_next _ branch]
  rcases entry with rfl | rfl <;> by_cases inside : regs 20 + regs 25 < regs 22 <;>
    simp [RV32Memory.run, execute, Op.eval, State.read, State.write, inside] <;>
    funext reg <;> by_cases zero : reg = 0 <;> simp [registers, zero]

end LeanKey.Machine.FourthGate

#print axioms LeanKey.Machine.FourthGate.run
