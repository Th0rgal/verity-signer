import verification.RV32Clear

set_option autoImplicit false

namespace LeanKey.Machine.CryptoReject

open LeanNative LeanNative.RV32Leaf

def Layout (fetch : Fetch) : Prop :=
  Clear.Region fetch 0x60073efa ∧
  fetchInst fetch 0x60073f24 = some (.jump 0x52) ∧
  Clear.Region fetch 0x60074010 ∧
  fetchInst fetch 0x6007403a = some (.jump 0xffffff3c)

instance (fetch : Fetch) : Decidable (Layout fetch) := by
  unfold Layout
  infer_instance

private theorem jump_to_suffix {fetch : Fetch} {pc offset : UInt32}
    (decoded : fetchInst fetch pc = some (.jump offset)) (target : pc + offset = 0x60073f76)
    (regs : Reg → UInt32) : RV32Leaf.run fetch 1 ⟨pc, regs⟩ = some ⟨0x60073f76, regs⟩ := by
  rw [run_next (inst := .jump offset) decoded]
  simp [RV32Leaf.run, execute, target]

theorem run {fetch : Fetch} (layout : Layout fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : RV32Memory.Writable) (permits : Wipe.Permits allowed)
    {pc : UInt32} (entry : pc = 0x60073efa ∨ pc = 0x60074010)
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) :
    ∃ last, RV32Memory.run fetch allowed 720892 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨0x60073f76, last⟩, Wipe.cleared data⟩ ∧ Preserved regs last := by
  obtain ⟨first, forward, second, backward⟩ := layout
  have region : Clear.Region fetch pc := entry.elim (fun h => h ▸ first) (fun h => h ▸ second)
  have jump (last : Reg → UInt32) :
      RV32Leaf.run fetch 1 ⟨pc + 42, last⟩ = some ⟨0x60073f76, last⟩ := by
    rcases entry with rfl | rfl
    · exact jump_to_suffix forward (by decide +kernel) last
    · exact jump_to_suffix backward (by decide +kernel) last
  obtain ⟨last, cleared, kept⟩ := Clear.run runtime region allowed permits regs data
  exact ⟨last, (RV32Memory.run_append cleared 1).trans (RV32Memory.lift_run (jump last) allowed _), kept⟩

end LeanKey.Machine.CryptoReject

#print axioms LeanKey.Machine.CryptoReject.run
