import verification.RV32Wipe

set_option autoImplicit false

namespace LeanKey.Machine.BoxCall

open LeanNative.RV32Leaf

def Code (fetch : Fetch) (pc upper lower : UInt32) : Prop :=
  fetchInst fetch pc = some (.li 10 0) ∧
  fetchInst fetch (pc + 2) = some (.li 11 0) ∧
  fetchInst fetch (pc + 4) = some (.auipc 1 upper) ∧
  fetchInst fetch (pc + 8) = some (.jalr 1 1 lower) ∧
  ((pc + 4 + upper + lower) &&& 0xfffffffe) = Wipe.boxPC ∧
  ((pc + 12) &&& 0xfffffffe) = pc + 12

instance decidableCode (fetch : Fetch) (pc upper lower : UInt32) :
    Decidable (Code fetch pc upper lower) := by
  unfold Code
  infer_instance

theorem call {fetch : Fetch} {pc upper lower : UInt32}
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (code : Code fetch pc upper lower) (regs : Reg → UInt32) :
    run fetch 8 ⟨pc, regs⟩ = some ⟨pc + 12, Wipe.called regs (pc + 12)⟩ := by
  obtain ⟨first, second, upperInst, lowerInst, target, ret⟩ := code
  simp only [UInt32.add_assoc] at target
  rw [run_next first]
  rw [run_next (inst := .li 11 0) (by exact second)]
  rw [run_next (inst := .auipc 1 upper) (by
    simpa [execute, UInt32.add_assoc] using upperInst)]
  rw [run_next (inst := .jalr 1 1 lower) (by
    simpa [execute, UInt32.add_assoc] using lowerInst)]
  simp only [Loaded, Wipe.boxPC, Wipe.boxBytes, UInt32.reduceAdd] at runtime
  rw [run_next (inst := .compact .or 10 10 11) (by
    simp [execute, State.read, State.write, UInt32.add_assoc, target]
    change fetchInst fetch 0x60062444 = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, runtime]; rfl)]
  rw [run_next (inst := .equality true false 10 0 6) (by
    simp [execute, State.read, State.write, UInt32.add_assoc, target]
    change fetchInst fetch 0x60062446 = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, runtime]; rfl)]
  rw [run_next (inst := .li 10 1) (by
    simp [execute, State.read, State.write, Op.eval, UInt32.add_assoc, target]
    change fetchInst fetch 0x60062448 = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, runtime]; rfl)]
  rw [run_next (inst := .jr 1) (by
    simp [execute, State.read, State.write, Op.eval, UInt32.add_assoc, target]
    change fetchInst fetch 0x6006244a = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, runtime]; rfl)]
  simp [run, execute, State.read, State.write, Op.eval, UInt32.add_assoc, ret]
  funext reg
  by_cases first : reg = 10
  · subst reg; rfl
  by_cases secondArg : reg = 11
  · subst reg; rfl
  by_cases linkReg : reg = 1
  · subst reg; rfl
  simp [Wipe.called, first, secondArg, linkReg]

end LeanKey.Machine.BoxCall

#print axioms LeanKey.Machine.BoxCall.call
