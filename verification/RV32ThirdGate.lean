import verification.RV32LaneLoad
import verification.RV32Frame

set_option autoImplicit false

namespace LeanKey.Machine.ThirdGate

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) (pc : UInt32) : Prop :=
  (pc = 0x60064396 ∨ pc = 0x60064252) ∧
  fetchInst fetch pc = some (.compact .add 26 26 25) ∧
  LaneLoad.Save fetch (pc + 2) 18 16 ∧
  fetchInst fetch (pc + 4) = some (if pc = 0x60064396 then .branch true 26 22 0xfffffec0
    else .branch false 26 22 0x148)

instance (fetch : Fetch) (pc : UInt32) : Decidable (Code fetch pc) := by
  unfold Code LaneLoad.Save; infer_instance

def registers (regs : Frame.Regs) : Frame.Regs := fun reg =>
  if reg = 26 then regs 26 + regs 25 else regs reg

def saved (regs : Frame.Regs) (data : RV32Memory.Bytes) :=
  RV32Word.store data (regs 2 + 16) (regs 18)

theorem run {fetch : Fetch} {pc : UInt32} (code : Code fetch pc)
    (allowed : Writable) (regs : Frame.Regs) (data : RV32Memory.Bytes)
    (writable : wordAllowed allowed (regs 2 + 16) = true) :
    RV32Memory.run fetch allowed 3 ⟨⟨pc, regs⟩, data⟩ = some
      ⟨⟨if regs 26 + regs 25 < regs 22 then 0x6006425a else 0x6006439e, registers regs⟩,
        saved regs data⟩ := by
  obtain ⟨entry, add, ⟨nr, ns, stack⟩, branch⟩ := code
  rw [reg_next _ add, stack_next ⟨true, 18, 16⟩]
  case notReg => exact nr
  case notByte => exact ns
  case decoded => exact stack
  case permitted => exact writable
  rw [reg_next (if pc = 0x60064396 then .branch true 26 22 0xfffffec0 else .branch false 26 22 0x148)
    (by simpa [stackExec, execute, UInt32.add_assoc] using branch)]
  rcases entry with rfl | rfl <;> by_cases inside : regs 26 + regs 25 < regs 22 <;>
    simp [RV32Memory.run, stackExec, StackOp.address, execute, Op.eval, State.read, State.write,
      saved, inside] <;> funext reg <;> by_cases zero : reg = 0 <;> simp [registers, zero]

theorem spill {fetch : Fetch} {pc : UInt32} {src : Reg} (code : LaneLoad.Save fetch pc src 12)
    (allowed : Writable) (regs : Frame.Regs) (data : RV32Memory.Bytes)
    (writable : wordAllowed allowed (regs 2 + 12) = true) :
    RV32Memory.run fetch allowed 1 ⟨⟨pc, regs⟩, data⟩ = some
      ⟨⟨pc + 2, regs⟩, RV32Word.store data (regs 2 + 12) (if src = 0 then 0 else regs src)⟩ := by
  rw [stack_next ⟨true, src, 12⟩]
  case notReg => exact code.1
  case notByte => exact code.2.1
  case decoded => exact code.2.2
  case permitted => exact writable
  rfl

end LeanKey.Machine.ThirdGate

#print axioms LeanKey.Machine.ThirdGate.run
#print axioms LeanKey.Machine.ThirdGate.spill
