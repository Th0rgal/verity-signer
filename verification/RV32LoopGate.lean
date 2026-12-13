import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanKey.Machine.LoopGate

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60064760 = some (.li 11 16) ∧
  fetchInst fetch 0x60064762 = some (.immediate 10 0 0x61000000) ∧
  fetchInst fetch 0x60064766 = none ∧ storeAt fetch 0x60064766 = none ∧
  stackAt fetch 0x60064766 = some ⟨false, 20, 100⟩ ∧
  fetchInst fetch 0x60064768 = some (.equality false false 20 11 10)

instance (fetch : Fetch) : Decidable (Code fetch) := by
  unfold Code
  infer_instance

def registers (regs : Reg → UInt32) (data : RV32Memory.Bytes) (reg : Reg) : UInt32 :=
  if reg = 20 then RV32Word.load data (regs 2 + 100)
  else if reg = 10 then 0x61000000
  else if reg = 11 then 16
  else regs reg

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable)
    (regs : Reg → UInt32) (data : RV32Memory.Bytes)
    (access : wordAllowed allowed (regs 2 + 100) = true) :
    RV32Memory.run fetch allowed 4 ⟨⟨0x60064760, regs⟩, data⟩ = some
      ⟨⟨if RV32Word.load data (regs 2 + 100) ≠ 16 then 0x60064772 else 0x6006476c,
        registers regs data⟩, data⟩ := by
  obtain ⟨limit, base, notReg, notStore, load, branch⟩ := code
  rw [reg_next _ limit, reg_next _ base, stack_next _ notReg notStore load (by exact access),
    reg_next _ branch]
  by_cases done : RV32Word.load data (regs 2 + 100) = 16 <;>
    simp [RV32Memory.run, stackExec, StackOp.address, execute, State.read, State.write, done] <;>
    funext reg <;> by_cases idx : reg = 20 <;> by_cases addr : reg = 10 <;>
    by_cases lim : reg = 11 <;> simp_all [registers]

end LeanKey.Machine.LoopGate

#print axioms LeanKey.Machine.LoopGate.run
