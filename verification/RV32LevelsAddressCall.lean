import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanKey.Machine.LevelsAddressCall

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Stack (fetch : Fetch) (pc : UInt32) (op : StackOp) : Prop :=
  fetchInst fetch pc = none ∧ storeAt fetch pc = none ∧ stackAt fetch pc = some op

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60069624 = some (.addi 16 1) ∧
  fetchInst fetch 0x60069626 = some (.li 13 2) ∧
  fetchInst fetch 0x60069628 = some (.compact .add 10 0 8) ∧
  Stack fetch 0x6006962a ⟨false, 11, 12⟩ ∧
  Stack fetch 0x6006962c ⟨false, 12, 16⟩ ∧
  fetchInst fetch 0x6006962e = some (.li 14 0) ∧
  Stack fetch 0x60069630 ⟨true, 16, 24⟩ ∧
  fetchInst fetch 0x60069632 = some (.compact .add 15 0 16) ∧
  fetchInst fetch 0x60069634 = some (.li 16 0) ∧
  fetchInst fetch 0x60069636 = some (.auipc 1 0xffffc000) ∧
  fetchInst fetch 0x6006963a = some (.jalr 1 1 0x436)

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code Stack; infer_instance

def registers (live : Reg → UInt32) (data : Bytes) (r : Reg) : UInt32 :=
  if r = 1 then 0x6006963e else
  if r = 10 then live 8 else
  if r = 11 then RV32Word.load data (live 2 + 12) else
  if r = 12 then RV32Word.load data (live 2 + 16) else
  if r = 13 then 2 else
  if r = 14 then 0 else
  if r = 15 then live 16 + 1 else
  if r = 16 then 0 else live r

def Access (allowed : Writable) (sp : UInt32) : Prop :=
  wordAllowed allowed (sp + 12) = true ∧ wordAllowed allowed (sp + 16) = true ∧
  wordAllowed allowed (sp + 24) = true

def saved (live : Reg → UInt32) (data : Bytes) :=
  RV32Word.store data (live 2 + 24) (live 16 + 1)

theorem saved_slot (live : Reg → UInt32) (data : Bytes) :
    RV32Word.load (saved live data) (live 2 + 24) = live 16 + 1 :=
  RV32Word.load_store _ _ _

theorem saved_other (live : Reg → UInt32) (data : Bytes) (addr : UInt32)
    (apart : ∀ i : Fin 4, addr ≠ live 2 + 24 + i.val.toUInt32) :
    saved live data addr = data addr :=
  RV32Word.store_other _ _ _ _ (by
    have h : addr ≠ live 2 + 24 + 0 := apart 0
    rwa [UInt32.add_zero] at h) (apart 1) (apart 2) (apart 3)

private def prepared (live : Reg → UInt32) (data : Bytes) (r : Reg) :=
  if r = 16 then live 16 + 1 else if r = 14 then 0 else if r = 13 then 2
  else if r = 12 then RV32Word.load data (live 2 + 16)
  else if r = 11 then RV32Word.load data (live 2 + 12)
  else if r = 10 then live 8 else live r

private theorem prepare {fetch} (code : Code fetch) (allowed : Writable) (live : Reg → UInt32)
    (data : Bytes) (access : Access allowed (live 2)) :
    RV32Memory.run fetch allowed 6 ⟨⟨0x60069624, live⟩, data⟩ =
      some ⟨⟨0x60069630, prepared live data⟩, data⟩ := by
  obtain ⟨i0, i1, i2, i3, i4, i5, _⟩ := code
  rw [reg_next _ i0, reg_next _ i1, reg_next _ i2]
  simp [execute, State.read, State.write, Op.eval]
  rw [stack_next _ i3.1 i3.2.1 i3.2.2 (by exact access.1),
    stack_next _ i4.1 i4.2.1 i4.2.2 (by exact access.2.1), reg_next _ i5]
  simp [RV32Memory.run, execute, State.read, State.write, stackExec, StackOp.address]
  funext r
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
  by_cases h16 : r = 16
  · subst r; rfl
  simp [prepared, *]

private def linked (live : Reg → UInt32) (r : Reg) :=
  if r = 1 then 0x6006963e else if r = 16 then 0 else if r = 15 then live 16 else live r

private theorem link {fetch} (code : Code fetch) (allowed : Writable) (live : Reg → UInt32)
    (data : Bytes) (access : wordAllowed allowed (live 2 + 24) = true) :
    RV32Memory.run fetch allowed 5 ⟨⟨0x60069630, live⟩, data⟩ =
      some ⟨⟨0x60065a6c, linked live⟩, RV32Word.store data (live 2 + 24) (live 16)⟩ := by
  obtain ⟨_, _, _, _, _, _, i6, i7, i8, i9, i10⟩ := code
  have tail : RV32Leaf.run fetch 4 ⟨0x60069632, live⟩ = some ⟨0x60065a6c, linked live⟩ := by
    rw [run_next i7, run_next i8, run_next i9, run_next i10]
    simp [RV32Leaf.run, execute, State.read, State.write, Op.eval]
    funext r
    by_cases h1 : r = 1
    · subst r; rfl
    by_cases h15 : r = 15
    · subst r; rfl
    by_cases h16 : r = 16
    · subst r; rfl
    simp [linked, *]
  rw [stack_next _ i6.1 i6.2.1 i6.2.2 (by exact access)]
  exact lift_run tail allowed _

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable) (live : Reg → UInt32)
    (data : Bytes) (access : Access allowed (live 2)) :
    RV32Memory.run fetch allowed 11 ⟨⟨0x60069624, live⟩, data⟩ =
      some ⟨⟨0x60065a6c, registers live data⟩, saved live data⟩ := by
  have next := link code allowed (prepared live data) data access.2.2
  have regs : linked (prepared live data) = registers live data := by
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
    by_cases h15 : r = 15
    · subst r; rfl
    by_cases h16 : r = 16
    · subst r; rfl
    simp [linked, prepared, registers, *]
  rw [regs] at next
  exact (RV32Memory.run_append (prepare code allowed live data access) 5).trans next

end LeanKey.Machine.LevelsAddressCall

#print axioms LeanKey.Machine.LevelsAddressCall.Code
#print axioms LeanKey.Machine.LevelsAddressCall.run
#print axioms LeanKey.Machine.LevelsAddressCall.saved_slot
#print axioms LeanKey.Machine.LevelsAddressCall.saved_other
