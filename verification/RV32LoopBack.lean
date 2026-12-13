import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanKey.Machine.LoopBack

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60064928 = some (.immediate 11 26 1) ∧
  fetchInst fetch 0x6006492c = none ∧ storeAt fetch 0x6006492c = none ∧
  stackAt fetch 0x6006492c = some ⟨false, 25, 116⟩ ∧
  fetchInst fetch 0x6006492e = some (.addi 25 8) ∧
  fetchInst fetch 0x60064930 = none ∧ storeAt fetch 0x60064930 = none ∧
  stackAt fetch 0x60064930 = some ⟨false, 9, 100⟩ ∧
  fetchInst fetch 0x60064932 = some (.addi 9 8) ∧
  fetchInst fetch 0x60064934 = some (.addi 20 0xfffffff8) ∧
  fetchInst fetch 0x60064936 = some (.addi 27 8) ∧
  fetchInst fetch 0x60064938 = some (.addi 21 8) ∧
  fetchInst fetch 0x6006493a = some (.addi 18 8) ∧
  fetchInst fetch 0x6006493c = none ∧ storeAt fetch 0x6006493c = none ∧
  stackAt fetch 0x6006493c = some ⟨false, 22, 120⟩ ∧
  fetchInst fetch 0x6006493e = some (.equality false true 11 0 0x474)

instance (fetch : Fetch) : Decidable (Code fetch) := by
  unfold Code
  infer_instance

def Access (allowed : Writable) (sp : UInt32) : Prop :=
  wordAllowed allowed (sp + 116) = true ∧ wordAllowed allowed (sp + 100) = true ∧
  wordAllowed allowed (sp + 120) = true

def registers (regs : Reg → UInt32) (data : RV32Memory.Bytes) (reg : Reg) : UInt32 :=
  let slot := fun off => RV32Word.load data (regs 2 + off)
  if reg = 22 then slot 120
  else if reg = 18 ∨ reg = 21 ∨ reg = 27 then regs reg + 8
  else if reg = 20 then regs 20 - 8
  else if reg = 9 then slot 100 + 8
  else if reg = 25 then slot 116 + 8
  else if reg = 11 then regs 26 + 1
  else regs reg

private def initial (regs : Reg → UInt32) (data : RV32Memory.Bytes) (reg : Reg) : UInt32 :=
  if reg = 9 then RV32Word.load data (regs 2 + 100) + 8
  else if reg = 25 then RV32Word.load data (regs 2 + 116) + 8
  else if reg = 11 then regs 26 + 1
  else regs reg

private theorem first {fetch : Fetch} (code : Code fetch) (allowed : Writable) (regs : Reg → UInt32)
    (data : RV32Memory.Bytes) (access : Access allowed (regs 2)) :
    RV32Memory.run fetch allowed 5 ⟨⟨0x60064928, regs⟩, data⟩ =
      some ⟨⟨0x60064934, initial regs data⟩, data⟩ := by
  obtain ⟨count, nr25, ns25, load25, inc25, nr9, ns9, load9, inc9, dec20, inc27,
    inc21, inc18, nr22, ns22, load22, branch⟩ := code
  obtain ⟨slot116, slot100, slot120⟩ := access
  rw [reg_next _ count, stack_next _ nr25 ns25 load25 (by exact slot116), reg_next _ inc25,
    stack_next _ nr9 ns9 load9 (by exact slot100), reg_next _ inc9]
  simp [RV32Memory.run, stackExec, StackOp.address, execute, State.read, State.write]
  funext reg
  by_cases r9 : reg = 9
  · subst reg; rfl
  by_cases r25 : reg = 25
  · subst reg; rfl
  by_cases r11 : reg = 11
  · subst reg; rfl
  simp [initial, *]

private def lastRegs (regs : Reg → UInt32) (data : RV32Memory.Bytes) (reg : Reg) : UInt32 :=
  if reg = 22 then RV32Word.load data (regs 2 + 120)
  else if reg = 18 ∨ reg = 21 ∨ reg = 27 then regs reg + 8
  else if reg = 20 then regs 20 - 8
  else regs reg

private theorem last {fetch : Fetch} (code : Code fetch) (allowed : Writable) (regs : Reg → UInt32)
    (data : RV32Memory.Bytes) (access : Access allowed (regs 2)) :
    RV32Memory.run fetch allowed 6 ⟨⟨0x60064934, regs⟩, data⟩ = some
      ⟨⟨if regs 11 = 0 then 0x60064db2 else 0x60064942, lastRegs regs data⟩, data⟩ := by
  obtain ⟨count, nr25, ns25, load25, inc25, nr9, ns9, load9, inc9, dec20, inc27,
    inc21, inc18, nr22, ns22, load22, branch⟩ := code
  obtain ⟨slot116, slot100, slot120⟩ := access
  rw [reg_next _ dec20, reg_next _ inc27, reg_next _ inc21, reg_next _ inc18]
  simp [execute, State.read, State.write]
  rw [stack_next _ nr22 ns22 load22 (by exact slot120), reg_next _ branch]
  simp [RV32Memory.run, stackExec, StackOp.address, execute, State.read, State.write]
  constructor
  · by_cases done : regs 11 = 0 <;> simp [done]
  · funext reg
    by_cases r22 : reg = 22
    · subst reg; rfl
    by_cases r18 : reg = 18
    · subst reg; rfl
    by_cases r21 : reg = 21
    · subst reg; rfl
    by_cases r27 : reg = 27
    · subst reg; rfl
    by_cases r20 : reg = 20
    · subst reg; change regs 20 + 0xfffffff8 = regs 20 - 8; rw [UInt32.sub_eq_add_neg]; rfl
    simp [lastRegs, *]

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable) (regs : Reg → UInt32)
    (data : RV32Memory.Bytes) (access : Access allowed (regs 2)) :
    RV32Memory.run fetch allowed 11 ⟨⟨0x60064928, regs⟩, data⟩ = some
      ⟨⟨if regs 26 + 1 = 0 then 0x60064db2 else 0x60064942, registers regs data⟩, data⟩ := by
  rw [show 11 = 5 + 6 by decide, run_append (first code allowed regs data access) 6,
    last code allowed (initial regs data) data access]
  suffices lastRegs (initial regs data) data = registers regs data by rw [this]; rfl
  funext reg
  simp only [lastRegs, initial, registers]
  split <;> simp_all
  split <;> simp_all
  · rcases ‹_ ∨ _ ∨ _› with h | h | h <;> subst reg <;> rfl

end LeanKey.Machine.LoopBack

#print axioms LeanKey.Machine.LoopBack.run
