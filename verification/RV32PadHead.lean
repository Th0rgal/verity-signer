import verification.RV32Frame

set_option autoImplicit false

namespace LeanKey.Machine.PadHead

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60064494 = none ∧ storeAt fetch 0x60064494 = none ∧
  stackAt fetch 0x60064494 = some ⟨false, 15, 120⟩ ∧
  fetchInst fetch 0x60064496 = some (.alu .xor 11 27 15) ∧
  fetchInst fetch 0x6006449a = some (.alu .sltu 11 0 11) ∧
  fetchInst fetch 0x6006449e = some (.addi 11 0xffffffff) ∧
  fetchInst fetch 0x600644a0 = none ∧ storeAt fetch 0x600644a0 = none ∧
  stackAt fetch 0x600644a0 = some ⟨false, 14, 48⟩ ∧
  fetchInst fetch 0x600644a2 = some (.compact .and 11 11 14) ∧
  fetchInst fetch 0x600644a4 = some (.alu .xor 11 21 11) ∧
  fetchInst fetch 0x600644a8 = some (.aluImm .and 11 11 255)

instance (fetch : Fetch) : Decidable (Code fetch) := by
  unfold Code
  infer_instance

def registers (regs : Frame.Regs) (data : RV32Memory.Bytes) (reg : Reg) : UInt32 :=
  let size := RV32Word.load data (regs 2 + 120)
  let tag := RV32Word.load data (regs 2 + 48)
  let mask := (Op.sltu.eval 0 (regs 27 ^^^ size) + 0xffffffff) &&& tag
  if reg = 11 then (regs 21 ^^^ mask) &&& 255 else
  if reg = 14 then tag else if reg = 15 then size else regs reg

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable) (regs : Frame.Regs)
    (data : RV32Memory.Bytes) (size : wordAllowed allowed (regs 2 + 120) = true)
    (tag : wordAllowed allowed (regs 2 + 48) = true) :
    RV32Memory.run fetch allowed 8 ⟨⟨0x60064494, regs⟩, data⟩ =
      some ⟨⟨0x600644ac, registers regs data⟩, data⟩ := by
  obtain ⟨nr, ns, len, diff, cmp, sub, nr', ns', dom, mask, add, low⟩ := code
  rw [stack_next ⟨false, 15, 120⟩ (by exact nr) (by exact ns) (by exact len) (by exact size)]
  rw [reg_next _ diff, reg_next _ cmp, reg_next _ sub]
  simp [stackExec, StackOp.address, execute, Op.eval, State.read, State.write]
  rw [stack_next ⟨false, 14, 48⟩ (by exact nr') (by exact ns') (by exact dom) (by exact tag)]
  rw [reg_next _ mask, reg_next _ add, reg_next _ low]
  simp [RV32Memory.run, stackExec, StackOp.address, execute, Op.eval, State.read, State.write]
  funext reg
  by_cases zero : reg = 0
  · simp [zero, registers]
  by_cases dst : reg = 11 <;> by_cases tagReg : reg = 14 <;>
    simp [registers, Op.eval, zero, dst, tagReg]

end LeanKey.Machine.PadHead

#print axioms LeanKey.Machine.PadHead.run
