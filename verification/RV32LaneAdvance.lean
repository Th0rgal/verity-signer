import verification.RV32CopyBlock

set_option autoImplicit false

namespace LeanKey.Machine.LaneAdvance

open LeanNative.RV32Leaf

def Code (fetch : Fetch) (pc : UInt32) (dst : Reg) (delta : UInt32) : Prop :=
  fetchInst fetch pc = some (.immediate dst 27 delta) ∧ CopyBlock.Call fetch (pc + 4)

instance (fetch : Fetch) (pc : UInt32) (dst : Reg) (delta : UInt32) :
    Decidable (Code fetch pc dst delta) := by
  unfold Code
  infer_instance

def advanced (regs : Reg → UInt32) (pc : UInt32) (dst : Reg) (delta : UInt32) : Reg → UInt32 :=
  Wipe.called (fun reg => if reg = dst then regs 27 + delta else regs reg) (pc + 16)

theorem run {fetch : Fetch} {pc : UInt32} {dst : Reg} {delta : UInt32}
    (code : Code fetch pc dst delta) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (regs : Reg → UInt32) (safe : dst ≠ 0) :
    LeanNative.RV32Leaf.run fetch 9 ⟨pc, regs⟩ =
      some ⟨pc + 16, advanced regs pc dst delta⟩ := by
  obtain ⟨addi, call⟩ := code
  unfold CopyBlock.Call at call
  dsimp only at call
  rw [run_next addi]
  let updated := fun reg => if reg = dst then regs 27 + delta else regs reg
  have write : (execute ⟨pc, regs⟩ (.immediate dst 27 delta)).regs = updated := by
    funext reg
    by_cases h : reg = dst <;> simp [execute, State.write, State.read, updated, h, safe]
  change LeanNative.RV32Leaf.run fetch 8
    ⟨pc + 4, (execute ⟨pc, regs⟩ (.immediate dst 27 delta)).regs⟩ = _
  rw [write]
  simpa only [advanced, UInt32.add_assoc, UInt32.reduceAdd] using BoxCall.call runtime call updated

end LeanKey.Machine.LaneAdvance

#print axioms LeanKey.Machine.LaneAdvance.run
