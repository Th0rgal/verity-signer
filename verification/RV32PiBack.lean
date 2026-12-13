import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanKey.Machine.PiBack

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60062f18 = some (.compact .add 24 0 25) ∧
  fetchInst fetch 0x60062f1a = some (.addi 26 2) ∧
  fetchInst fetch 0x60062f1c = some (.addi 21 8) ∧
  fetchInst fetch 0x60062f1e = none ∧ storeAt fetch 0x60062f1e = none ∧
  stackAt fetch 0x60062f1e = some ⟨false, 23, 32⟩ ∧
  fetchInst fetch 0x60062f20 = some (.addi 23 1) ∧
  fetchInst fetch 0x60062f22 = some (.compact .add 25 0 18) ∧
  fetchInst fetch 0x60062f24 = some (.immediate 25 18 1) ∧
  fetchInst fetch 0x60062f28 = none ∧ storeAt fetch 0x60062f28 = none ∧
  stackAt fetch 0x60062f28 = some ⟨false, 18, 28⟩ ∧
  fetchInst fetch 0x60062f2a = some (.addi 18 1) ∧
  fetchInst fetch 0x60062f2c = some (.immediate 10 0 192) ∧
  fetchInst fetch 0x60062f30 = some (.equality false true 21 10 0x9e0)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def Access (allowed : Writable) (sp : UInt32) : Prop :=
  wordAllowed allowed (sp + 32) = true ∧ wordAllowed allowed (sp + 28) = true

def registers (regs : Reg → UInt32) (data : Bytes) (r : Reg) : UInt32 :=
  if r = 10 then 192
  else if r = 18 then RV32Word.load data (regs 2 + 28) + 1
  else if r = 25 then regs 18 + 1
  else if r = 23 then RV32Word.load data (regs 2 + 32) + 1
  else if r = 21 then regs 21 + 8
  else if r = 26 then regs 26 + 2
  else if r = 24 then regs 25
  else regs r

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable) (regs : Reg → UInt32)
    (data : Bytes) (access : Access allowed (regs 2)) :
    RV32Memory.run fetch allowed 11 ⟨⟨0x60062f18, regs⟩, data⟩ =
      some ⟨⟨if regs 21 + 8 = 192 then 0x60063910 else 0x60062f34, registers regs data⟩, data⟩ := by
  obtain ⟨move24, inc26, inc21, nr32, ns32, load32, inc23, move25, inc25,
    nr28, ns28, load28, inc18, limit, branch⟩ := code
  rw [reg_next _ move24, reg_next _ inc26, reg_next _ inc21,
    stack_next _ nr32 ns32 load32 (by exact access.1), reg_next _ inc23,
    reg_next _ move25, reg_next _ inc25, stack_next _ nr28 ns28 load28 (by exact access.2),
    reg_next _ inc18, reg_next _ limit, reg_next _ branch]
  simp [RV32Memory.run, stackExec, StackOp.address, execute, Op.eval, State.read, State.write]
  constructor
  · by_cases exit : regs 21 + 8 = 192 <;> simp [exit]
  · funext r
    by_cases zero : r = 0
    · subst r; rfl
    simp (config := { contextual := true }) [registers, zero]

end LeanKey.Machine.PiBack

#print axioms LeanKey.Machine.PiBack.run
