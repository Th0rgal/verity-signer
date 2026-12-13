import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanKey.Machine.ChainCall

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60065a22 = some (.li 10 1) ∧
  fetchInst fetch 0x60065a24 = some (.immediate 12 0 58) ∧
  fetchInst fetch 0x60065a28 = some (.li 14 18) ∧
  fetchInst fetch 0x60065a2a = some (.compact .add 11 0 21) ∧
  fetchInst fetch 0x60065a2c = some (.compact .add 13 0 19) ∧
  fetchInst fetch 0x60065a2e = some (.compact .add 15 0 20) ∧
  fetchInst fetch 0x60065a30 = some (.auipc 1 0xfffff000) ∧
  fetchInst fetch 0x60065a34 = some (.jalr 1 1 0x3a6)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def registers (live : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 1 then 0x60065a38 else if r = 10 then 1 else if r = 11 then live 21
  else if r = 12 then 58 else if r = 13 then live 19 else if r = 14 then 18
  else if r = 15 then live 20 else live r

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable)
    (live : Reg → UInt32) (data : Bytes) :
    RV32Memory.run fetch allowed 8 ⟨⟨0x60065a22, live⟩, data⟩ =
      some ⟨⟨0x60064dd6, registers live⟩, data⟩ := by
  obtain ⟨domain, length, size, source, dest, base, upper, jump⟩ := code
  rw [reg_next _ domain, reg_next _ length, reg_next _ size, reg_next _ source,
    reg_next _ dest, reg_next _ base, reg_next _ upper, reg_next _ jump]
  simp [RV32Memory.run, execute, Op.eval, State.read, State.write]
  funext r
  repeat' first | split <;> rename_i h | subst r <;> rfl | simp_all [registers]

def BackCode (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60065a38 = some (.addi 9 1) ∧
  fetchInst fetch 0x60065a3a = some (.compact .add 8 0 10) ∧
  fetchInst fetch 0x60065a3c = some (.equality false false 18 9 (0 - 0x76))

instance (fetch : Fetch) : Decidable (BackCode fetch) := by unfold BackCode; infer_instance

def backRegisters (live : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 8 then live 10 else if r = 9 then live 9 + 1 else live r

theorem backRun {fetch : Fetch} (code : BackCode fetch) (allowed : Writable)
    (live : Reg → UInt32) (data : Bytes) :
    RV32Memory.run fetch allowed 3 ⟨⟨0x60065a38, live⟩, data⟩ =
      some ⟨⟨if live 9 + 1 = live 18 then 0x60065a40 else 0x600659c6, backRegisters live⟩, data⟩ := by
  obtain ⟨inc, result, branch⟩ := code
  rw [reg_next _ inc, reg_next _ result, reg_next _ branch]
  simp [RV32Memory.run, execute, Op.eval, State.read, State.write]
  constructor
  · by_cases eq : live 9 + 1 = live 18 <;> simp [eq, eq_comm (a := live 18)] <;> rfl
  · funext r
    by_cases h : r = 8
    · subst r; rfl
    by_cases h' : r = 9 <;> simp [backRegisters, h, h']

end LeanKey.Machine.ChainCall

#print axioms LeanKey.Machine.ChainCall.Code
#print axioms LeanKey.Machine.ChainCall.BackCode
#print axioms LeanKey.Machine.ChainCall.run
#print axioms LeanKey.Machine.ChainCall.backRun
