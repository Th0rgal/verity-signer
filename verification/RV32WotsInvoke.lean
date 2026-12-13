import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanKey.Machine.WotsInvoke

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60066458 = some (.immediate 10 0 700) ∧
  fetchInst fetch 0x6006645c = some (.immediate 11 0 58) ∧
  fetchInst fetch 0x60066460 = some (.compact .add 12 0 18) ∧
  fetchInst fetch 0x60066462 = some (.li 13 0) ∧
  fetchInst fetch 0x60066464 = none ∧
  storeAt fetch 0x60066464 = none ∧
  stackAt fetch 0x60066464 = some ⟨false, 14, 72⟩ ∧
  fetchInst fetch 0x60066466 = some (.auipc 1 0xfffff000) ∧
  fetchInst fetch 0x6006646a = some (.jalr 1 1 0x510)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def registers (live : Reg → UInt32) (data : Bytes) (r : Reg) : UInt32 :=
  if r = 1 then 0x6006646e else
  if r = 10 then 700 else
  if r = 11 then 58 else
  if r = 12 then live 18 else
  if r = 13 then 0 else
  if r = 14 then RV32Word.load data (live 2 + 72) else
  live r

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable)
    (live : Reg → UInt32) (data : Bytes) (access : wordAllowed allowed (live 2 + 72) = true) :
    RV32Memory.run fetch allowed 7 ⟨⟨0x60066458, live⟩, data⟩ =
      some ⟨⟨0x60065976, registers live data⟩, data⟩ := by
  obtain ⟨i0, i1, i2, i3, nr, ns, i4, i5, i6⟩ := code
  rw [reg_next _ i0, reg_next _ i1, reg_next _ i2, reg_next _ i3,
    stack_next _ nr ns i4 (by exact access), reg_next _ i5, reg_next _ i6]
  simp [RV32Memory.run, stackExec, StackOp.address, execute, Op.eval, State.read, State.write]
  funext r
  by_cases h1 : r = 1
  · subst r; rfl
  by_cases h10 : r = 10
  · subst r; rfl
  by_cases h11 : r = 11
  · subst r; rfl
  by_cases h12 : r = 12
  · subst r; rfl
  by_cases h13 : r = 13
  · subst r; rfl
  by_cases h14 : r = 14
  · subst r; rfl
  simp [registers, *]

end LeanKey.Machine.WotsInvoke

#print axioms LeanKey.Machine.WotsInvoke.Code
#print axioms LeanKey.Machine.WotsInvoke.run
