import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanKey.Machine.LoopReadGate

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x600649da = some (.alu .add 23 8 25) ∧
  fetchInst fetch 0x600649de = some (.immediate 10 23 8) ∧
  fetchInst fetch 0x600649e2 = none ∧ storeAt fetch 0x600649e2 = none ∧
  stackAt fetch 0x600649e2 = some ⟨false, 11, 52⟩ ∧
  fetchInst fetch 0x600649e4 = none ∧ storeAt fetch 0x600649e4 = none ∧
  stackAt fetch 0x600649e4 = some ⟨true, 25, 116⟩ ∧
  fetchInst fetch 0x600649e6 = some (.equality true true 11 0 0xee)

instance (fetch : Fetch) : Decidable (Code fetch) := by
  unfold Code
  infer_instance

def Access (allowed : Writable) (sp : UInt32) : Prop :=
  wordAllowed allowed (sp + 52) = true ∧ wordAllowed allowed (sp + 116) = true

def registers (regs : Reg → UInt32) (data : RV32Memory.Bytes) (reg : Reg) : UInt32 :=
  let sum := regs 8 + regs 25
  if reg = 11 then RV32Word.load data (regs 2 + 52)
  else if reg = 10 then sum + 8
  else if reg = 23 then sum
  else regs reg

def saved (regs : Reg → UInt32) (data : RV32Memory.Bytes) : RV32Memory.Bytes :=
  RV32Word.store data (regs 2 + 116) (regs 25)

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable)
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) (access : Access allowed (regs 2)) :
    RV32Memory.run fetch allowed 5 ⟨⟨0x600649da, regs⟩, data⟩ = some
      ⟨⟨if RV32Word.load data (regs 2 + 52) = 0 then 0x60064ad4 else 0x600649e8,
        registers regs data⟩, saved regs data⟩ := by
  obtain ⟨add, offset, loadReg, loadStore, load, saveReg, saveStore, save, branch⟩ := code
  rw [reg_next _ add, reg_next _ offset, stack_next _ loadReg loadStore load (by exact access.1),
    stack_next _ saveReg saveStore save (by exact access.2), reg_next _ branch]
  by_cases zero : RV32Word.load data (regs 2 + 52) = 0 <;>
    simp [RV32Memory.run, stackExec, StackOp.address, execute, Op.eval, State.read, State.write,
      saved, zero] <;> funext reg <;>
    by_cases flag : reg = 11 <;> by_cases addr : reg = 10 <;> by_cases sum : reg = 23 <;>
    simp_all [registers]

end LeanKey.Machine.LoopReadGate

#print axioms LeanKey.Machine.LoopReadGate.run
