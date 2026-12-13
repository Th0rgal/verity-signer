import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanKey.Machine.LevelsSetup

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x600695f4 = some (.compact .add 22 0 14) ∧
  fetchInst fetch 0x600695f6 = some (.immediate 10 0 0x61000000) ∧
  fetchInst fetch 0x600695fa = some (.immediate 9 10 0) ∧
  fetchInst fetch 0x600695fe = some (.li 10 0x10000) ∧
  fetchInst fetch 0x60069600 = some (.immediate 27 10 0xffffffdc) ∧
  fetchInst fetch 0x60069604 = some (.li 26 1) ∧
  fetchInst fetch 0x60069606 = some (.li 10 0xffff0000) ∧
  fetchInst fetch 0x60069608 = some (.immediate 25 10 17) ∧
  fetchInst fetch 0x6006960c = some (.immediate 19 10 0x1a1) ∧
  fetchInst fetch 0x60069610 = some (.jump 0x14)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def registers (live : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 9 then 0x61000000 else
  if r = 10 then 0xffff0000 else
  if r = 19 then 0xffff01a1 else
  if r = 22 then live 14 else
  if r = 25 then 0xffff0011 else
  if r = 26 then 1 else
  if r = 27 then 0xffdc else live r

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable) (live : Reg → UInt32)
    (data : Bytes) :
    RV32Memory.run fetch allowed 10 ⟨⟨0x600695f4, live⟩, data⟩ =
      some ⟨⟨0x60069624, registers live⟩, data⟩ := by
  obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := code
  rw [reg_next _ i0, reg_next _ i1, reg_next _ i2]
  simp [execute, State.read, State.write, Op.eval]
  rw [reg_next _ i3, reg_next _ i4, reg_next _ i5]
  simp [execute, State.read, State.write]
  rw [reg_next _ i6, reg_next _ i7, reg_next _ i8]
  simp [execute, State.read, State.write]
  rw [reg_next _ i9]
  simp [RV32Memory.run, execute]
  funext r
  by_cases h9 : r = 9
  · subst r; rfl
  by_cases h10 : r = 10
  · subst r; rfl
  by_cases h19 : r = 19
  · subst r; rfl
  by_cases h22 : r = 22
  · subst r; rfl
  by_cases h25 : r = 25
  · subst r; rfl
  by_cases h26 : r = 26
  · subst r; rfl
  by_cases h27 : r = 27
  · subst r; rfl
  simp [registers, *]

end LeanKey.Machine.LevelsSetup

#print axioms LeanKey.Machine.LevelsSetup.Code
#print axioms LeanKey.Machine.LevelsSetup.run
