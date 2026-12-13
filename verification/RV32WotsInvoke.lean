import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanKey.Machine.WotsInvoke

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def At (fetch : Fetch) (pc offset : UInt32) : Prop :=
  fetchInst fetch pc = some (.immediate 10 0 700) ∧
  fetchInst fetch (pc + 4) = some (.immediate 11 0 58) ∧
  fetchInst fetch (pc + 8) = some (.compact .add 12 0 18) ∧
  fetchInst fetch (pc + 10) = some (.li 13 0) ∧
  fetchInst fetch (pc + 12) = none ∧
  storeAt fetch (pc + 12) = none ∧
  stackAt fetch (pc + 12) = some ⟨false, 14, 72⟩ ∧
  fetchInst fetch (pc + 14) = some (.auipc 1 0xfffff000) ∧
  fetchInst fetch (pc + 18) = some (.jalr 1 1 offset)

instance (fetch pc offset) : Decidable (At fetch pc offset) := by unfold At; infer_instance

abbrev Code (fetch : Fetch) := At fetch 0x60066458 0x510
abbrev NextCode (fetch : Fetch) := At fetch 0x60066a9e 0xfffffeca

def registers (link : UInt32) (live : Reg → UInt32) (data : Bytes) (r : Reg) : UInt32 :=
  if r = 1 then link else
  if r = 10 then 700 else
  if r = 11 then 58 else
  if r = 12 then live 18 else
  if r = 13 then 0 else
  if r = 14 then RV32Word.load data (live 2 + 72) else
  live r

theorem call {fetch : Fetch} {pc offset : UInt32} (code : At fetch pc offset)
    (site : (pc = 0x60066458 ∧ offset = 0x510) ∨ (pc = 0x60066a9e ∧ offset = 0xfffffeca)) (allowed : Writable)
    (live : Reg → UInt32) (data : Bytes) (access : wordAllowed allowed (live 2 + 72) = true) :
    RV32Memory.run fetch allowed 7 ⟨⟨pc, live⟩, data⟩ =
      some ⟨⟨0x60065976, registers (pc + 22) live data⟩, data⟩ := by
  obtain ⟨i0, i1, i2, i3, nr, ns, i4, i5, i6⟩ := code
  rcases site with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals rw [reg_next _ i0, reg_next _ i1, reg_next _ i2, reg_next _ i3,
    stack_next _ nr ns i4 (by exact access), reg_next _ i5, reg_next _ i6]
  all_goals
    simp [RV32Memory.run, stackExec, StackOp.address, execute, Op.eval, State.read, State.write]
    funext reg
    by_cases link : reg = 1
    · subst reg; rfl
    by_cases src : reg = 10
    · subst reg; rfl
    by_cases len : reg = 11
    · subst reg; rfl
    by_cases ptr : reg = 12
    · subst reg; rfl
    by_cases start : reg = 13
    · subst reg; rfl
    by_cases stop : reg = 14
    · subst reg; rfl
    simp [registers, *]

end LeanKey.Machine.WotsInvoke

#print axioms LeanKey.Machine.WotsInvoke.Code
#print axioms LeanKey.Machine.WotsInvoke.call
#print axioms LeanKey.Machine.WotsInvoke.NextCode
