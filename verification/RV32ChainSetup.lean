import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanKey.Machine.ChainSetup

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60065990 = some (.compact .add 8 0 12) ∧
  fetchInst fetch 0x60065992 = some (.branch false 13 14 0xae) ∧
  fetchInst fetch 0x60065996 = some (.compact .add 21 0 10) ∧
  fetchInst fetch 0x60065998 = some (.immediate 22 10 36) ∧
  fetchInst fetch 0x6006599c = some (.srli 10 22 16) ∧
  fetchInst fetch 0x600659a0 = some (.equality true false 10 0 0xbe) ∧
  fetchInst fetch 0x600659a2 = some (.compact .add 18 0 14) ∧
  fetchInst fetch 0x600659a4 = some (.compact .add 9 0 13) ∧
  fetchInst fetch 0x600659a6 = some (.immediate 19 21 40) ∧
  fetchInst fetch 0x600659aa = some (.immediate 10 0 0x61000000) ∧
  fetchInst fetch 0x600659ae = some (.immediate 20 10 0) ∧
  fetchInst fetch 0x600659b2 = some (.compact .add 22 22 20) ∧
  fetchInst fetch 0x600659b4 = some (.alu .add 23 20 21) ∧
  fetchInst fetch 0x600659b8 = some (.li 10 0x10000) ∧
  fetchInst fetch 0x600659ba = some (.immediate 24 10 0xffffffdb) ∧
  fetchInst fetch 0x600659be = some (.immediate 25 10 0xffffffda) ∧
  fetchInst fetch 0x600659c2 = some (.immediate 26 10 0xffffffd9)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def registers (live : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 8 then live 12 else
  if r = 9 then live 13 else
  if r = 10 then 65536 else
  if r = 18 then live 14 else
  if r = 19 then 740 else
  if r = 20 then 0x61000000 else
  if r = 21 then 700 else
  if r = 22 then 0x610002e0 else
  if r = 23 then 0x610002bc else
  if r = 24 then 65499 else
  if r = 25 then 65498 else
  if r = 26 then 65497 else
  live r

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable)
    (live : Reg → UInt32) (data : Bytes) (source : live 10 = 700) (active : live 13 < live 14) :
    RV32Memory.run fetch allowed 17 ⟨⟨0x60065990, live⟩, data⟩ =
      some ⟨⟨0x600659c6, registers live⟩, data⟩ := by
  obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16⟩ := code
  rw [reg_next _ i0, reg_next _ i1]
  simp [execute, Op.eval, State.read, State.write, active]
  rw [reg_next _ i2, reg_next _ i3, reg_next _ i4, reg_next _ i5]
  simp [execute, Op.eval, State.read, State.write, source]
  rw [reg_next _ i6, reg_next _ i7, reg_next _ i8, reg_next _ i9, reg_next _ i10,
    reg_next _ i11, reg_next _ i12, reg_next _ i13, reg_next _ i14, reg_next _ i15, reg_next _ i16]
  simp [RV32Memory.run, execute, Op.eval, State.read, State.write]
  constructor
  · decide
  funext r
  by_cases h8 : r = 8
  · subst r; rfl
  by_cases h9 : r = 9
  · subst r; rfl
  by_cases h10 : r = 10
  · subst r; rfl
  by_cases h18 : r = 18
  · subst r; rfl
  by_cases h19 : r = 19
  · subst r; rfl
  by_cases h20 : r = 20
  · subst r; rfl
  by_cases h21 : r = 21
  · subst r; rfl
  by_cases h22 : r = 22
  · subst r; rfl
  by_cases h23 : r = 23
  · subst r; rfl
  by_cases h24 : r = 24
  · subst r; rfl
  by_cases h25 : r = 25
  · subst r; rfl
  by_cases h26 : r = 26
  · subst r; rfl
  simp [registers, *]

end LeanKey.Machine.ChainSetup

#print axioms LeanKey.Machine.ChainSetup.Code
#print axioms LeanKey.Machine.ChainSetup.run
