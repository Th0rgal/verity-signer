import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanKey.Machine.LeavesSetup

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60069e42 = some (.compact .add 25 0 15) ∧
  fetchInst fetch 0x60069e44 = some (.compact .add 18 0 14) ∧
  fetchInst fetch 0x60069e46 = some (.compact .add 19 0 12) ∧
  fetchInst fetch 0x60069e48 = some (.compact .add 20 0 11) ∧
  fetchInst fetch 0x60069e4a = some (.li 11 18) ∧
  fetchInst fetch 0x60069e4c = some (.alu .mul 21 15 11) ∧
  fetchInst fetch 0x60069e50 = some (.compact .add 21 21 13) ∧
  fetchInst fetch 0x60069e52 = some (.immediate 11 0 0x61000000) ∧
  fetchInst fetch 0x60069e56 = some (.immediate 9 11 0) ∧
  fetchInst fetch 0x60069e5a = some (.li 11 0x1000) ∧
  fetchInst fetch 0x60069e5c = some (.immediate 22 11 0xfffffca8) ∧
  fetchInst fetch 0x60069e60 = some (.immediate 26 9 0x7ff) ∧
  fetchInst fetch 0x60069e64 = some (.li 11 0xffff0000) ∧
  fetchInst fetch 0x60069e66 = some (.immediate 12 11 17) ∧
  fetchInst fetch 0x60069e6a = none ∧
  storeAt fetch 0x60069e6a = none ∧
  stackAt fetch 0x60069e6a = some ⟨true, 12, 8⟩ ∧
  fetchInst fetch 0x60069e6c = some (.immediate 27 11 0x1a1) ∧
  fetchInst fetch 0x60069e70 = some (.li 23 25) ∧
  fetchInst fetch 0x60069e72 = some (.cshift true 23 7) ∧
  fetchInst fetch 0x60069e74 = some (.jump 0x1e)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def registers (live : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 9 then 0x61000000 else
  if r = 11 then 0xffff0000 else
  if r = 12 then 0xffff0011 else
  if r = 18 then live 14 else
  if r = 19 then live 12 else
  if r = 20 then live 11 else
  if r = 21 then live 15 * 18 + live 13 else
  if r = 22 then 0xca8 else
  if r = 23 then 3200 else
  if r = 25 then live 15 else
  if r = 26 then 0x610007ff else
  if r = 27 then 0xffff01a1 else live r

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable)
    (live : Reg → UInt32) (data : Bytes) (access : wordAllowed allowed (live 2 + 8) = true) :
    RV32Memory.run fetch allowed 19 ⟨⟨0x60069e42, live⟩, data⟩ =
      some ⟨⟨0x60069e92, registers live⟩, RV32Word.store data (live 2 + 8) 0xffff0011⟩ := by
  obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20⟩ := code
  rw [reg_next _ i0,
    reg_next _ i1,
    reg_next _ i2]
  simp [execute, State.read, State.write, Op.eval]
  rw [reg_next _ i3,
    reg_next _ i4,
    reg_next _ i5]
  simp [execute, State.read, State.write, Op.eval]
  rw [reg_next _ i6,
    reg_next _ i7,
    reg_next _ i8]
  simp [execute, State.read, State.write, Op.eval]
  rw [reg_next _ i9,
    reg_next _ i10,
    reg_next _ i11]
  simp [execute, State.read, State.write]
  rw [reg_next _ i12,
    reg_next _ i13,
    stack_next _ i14 i15 i16 (by exact access)]
  simp [execute, State.read, State.write, stackExec, StackOp.address]
  rw [reg_next _ i17,
    reg_next _ i18,
    reg_next _ i19,
    reg_next _ i20]
  simp [RV32Memory.run, execute, State.read, State.write]
  funext r
  by_cases h9 : r = 9
  · subst r; rfl
  by_cases h11 : r = 11
  · subst r; rfl
  by_cases h12 : r = 12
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
  by_cases h25 : r = 25
  · subst r; rfl
  by_cases h26 : r = 26
  · subst r; rfl
  by_cases h27 : r = 27
  · subst r; rfl
  simp [registers, *]

def CallCode (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60069e92 = some (.li 13 5) ∧
  fetchInst fetch 0x60069e94 = some (.compact .add 11 0 20) ∧
  fetchInst fetch 0x60069e96 = some (.compact .add 12 0 19) ∧
  fetchInst fetch 0x60069e98 = some (.compact .add 14 0 25) ∧
  fetchInst fetch 0x60069e9a = some (.li 15 0) ∧
  fetchInst fetch 0x60069e9c = some (.li 16 0) ∧
  fetchInst fetch 0x60069e9e = some (.auipc 1 0xffffc000) ∧
  fetchInst fetch 0x60069ea2 = some (.jalr 1 1 0xfffffbce)

instance (fetch : Fetch) : Decidable (CallCode fetch) := by unfold CallCode; infer_instance

def callRegisters (live : Reg → UInt32) (r : Reg) : UInt32 :=
  if r = 1 then 0x60069ea6 else
  if r = 11 then live 20 else
  if r = 12 then live 19 else
  if r = 13 then 5 else
  if r = 14 then live 25 else
  if r = 15 then 0 else
  if r = 16 then 0 else live r

theorem callRun {fetch : Fetch} (code : CallCode fetch) (allowed : Writable)
    (live : Reg → UInt32) (data : Bytes) :
    RV32Memory.run fetch allowed 8 ⟨⟨0x60069e92, live⟩, data⟩ =
      some ⟨⟨0x60065a6c, callRegisters live⟩, data⟩ := by
  obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7⟩ := code
  rw [reg_next _ i0,
    reg_next _ i1,
    reg_next _ i2,
    reg_next _ i3,
    reg_next _ i4,
    reg_next _ i5,
    reg_next _ i6,
    reg_next _ i7]
  simp [RV32Memory.run, execute, Op.eval, State.read, State.write]
  funext r
  by_cases h1 : r = 1
  · subst r; rfl
  by_cases h11 : r = 11
  · subst r; rfl
  by_cases h12 : r = 12
  · subst r; rfl
  by_cases h13 : r = 13
  · subst r; rfl
  by_cases h14 : r = 14
  · subst r; rfl
  by_cases h15 : r = 15
  · subst r; rfl
  by_cases h16 : r = 16
  · subst r; rfl
  simp [callRegisters, *]

end LeanKey.Machine.LeavesSetup

#print axioms LeanKey.Machine.LeavesSetup.run
#print axioms LeanKey.Machine.LeavesSetup.callRun
