import verification.RV32Frame

set_option autoImplicit false

namespace LeanKey.Machine.SecondGate

open LeanNative LeanNative.RV32Leaf

def Code (fetch : Fetch) (pc : UInt32) : Prop :=
  (pc = 0x6006424a ∨ pc = 0x6006436a) ∧
  fetchInst fetch pc = some (.compact .add 18 18 25) ∧
  fetchInst fetch (pc + 2) = some (if pc = 0x6006424a then .branch true 18 22 0x124
    else .branch false 18 22 0xfffffee4)

instance (fetch : Fetch) (pc : UInt32) : Decidable (Code fetch pc) := by
  unfold Code
  infer_instance

def registers (regs : Frame.Regs) : Frame.Regs := fun reg =>
  if reg = 18 then regs 18 + regs 25 else regs reg

theorem run {fetch : Fetch} {pc : UInt32} (code : Code fetch pc)
    (allowed : RV32Memory.Writable) (regs : Frame.Regs) (data : RV32Memory.Bytes) :
    RV32Memory.run fetch allowed 2 ⟨⟨pc, regs⟩, data⟩ = some
      ⟨⟨if regs 18 + regs 25 < regs 22 then 0x60064370 else 0x60064250, registers regs⟩, data⟩ := by
  obtain ⟨entry, add, branch⟩ := code
  rw [RV32Memory.reg_next _ add, RV32Memory.reg_next _ branch]
  rcases entry with rfl | rfl <;> by_cases inside : regs 18 + regs 25 < regs 22 <;>
    simp [RV32Memory.run, execute, Op.eval, State.read, State.write, inside] <;>
    funext reg <;> by_cases zero : reg = 0 <;> simp [registers, zero]

end LeanKey.Machine.SecondGate

#print axioms LeanKey.Machine.SecondGate.run
