import verification.RV32LaneLoad
import verification.RV32Frame

set_option autoImplicit false

namespace LeanKey.Machine.FifthGate

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) (pc : UInt32) : Prop :=
  (pc = 0x600643ce ∨ pc = 0x6006428c) ∧
  fetchInst fetch pc = some (.compact .add 23 23 25) ∧
  LaneLoad.Save fetch (pc + 2) 19 8 ∧
  fetchInst fetch (pc + 4) = some (if pc = 0x600643ce then .branch true 23 22 0xfffffec2
    else .branch false 23 22 0x146)

instance (fetch : Fetch) (pc : UInt32) : Decidable (Code fetch pc) := by
  unfold Code LaneLoad.Save; infer_instance

def registers (regs : Frame.Regs) : Frame.Regs := fun reg =>
  if reg = 23 then regs 23 + regs 25 else regs reg

def saved (regs : Frame.Regs) (data : RV32Memory.Bytes) :=
  RV32Word.store data (regs 2 + 8) (regs 19)

theorem run {fetch : Fetch} {pc : UInt32} (code : Code fetch pc)
    (allowed : Writable) (regs : Frame.Regs) (data : RV32Memory.Bytes)
    (writable : wordAllowed allowed (regs 2 + 8) = true) :
    RV32Memory.run fetch allowed 3 ⟨⟨pc, regs⟩, data⟩ = some
      ⟨⟨if regs 23 + regs 25 < regs 22 then 0x60064294 else 0x600643d6, registers regs⟩,
        saved regs data⟩ := by
  obtain ⟨entry, add, ⟨nr, ns, stack⟩, branch⟩ := code
  rw [reg_next _ add, stack_next ⟨true, 19, 8⟩]
  case notReg => exact nr
  case notByte => exact ns
  case decoded => exact stack
  case permitted => exact writable
  rw [reg_next (if pc = 0x600643ce then .branch true 23 22 0xfffffec2 else .branch false 23 22 0x146)
    (by simpa [stackExec, execute, UInt32.add_assoc] using branch)]
  rcases entry with rfl | rfl <;> by_cases inside : regs 23 + regs 25 < regs 22 <;>
    simp [RV32Memory.run, stackExec, StackOp.address, execute, Op.eval, State.read, State.write,
      saved, inside] <;> funext reg <;> by_cases zero : reg = 0 <;> simp [registers, zero]

end LeanKey.Machine.FifthGate

#print axioms LeanKey.Machine.FifthGate.run
