import verification.RV32LeavesAll
import verification.RV32LeafSeed

set_option autoImplicit false

namespace LeanKey.Machine.LeafAddress

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast LeafIndex

def Kept (before after : Frame.Regs) :=
  ∀ reg, reg = 2 ∨ reg = 9 ∨ (18 ≤ reg ∧ reg ≤ 27 ∧ reg ≠ 24) → after reg = before reg

theorem live {index : UInt32} {before after : Frame.Regs} (prior : Live index before)
    (same : Kept before after) : Live index after := by
  obtain ⟨stack, ptr, count, tree, layer, dst, seeds, chunk, leaf, base, limit⟩ := prior
  constructor <;> rw [same _ (by decide)] <;> assumption

theorem invoke {fetch : Fetch} (code : Address.Code fetch) {regs : Frame.Regs}
    (top : regs 2 = 0x611ffff0) {index kind link : UInt32} {buf : Buf} {prior : Machine}
    (entry : Live index prior.cpu.regs) (pc : prior.cpu.pc = KeygenInit.target)
    (rep : Frame.Represents prior.data buf) (ra : prior.cpu.regs 1 = link)
    (args : prior.cpu.regs 10 = Wipe.base ∧ prior.cpu.regs 11 = 2 ∧ prior.cpu.regs 12 = 0 ∧
      prior.cpu.regs 13 = kind ∧ prior.cpu.regs 14 = index ∧ prior.cpu.regs 15 = 0 ∧ prior.cpu.regs 16 = 0) :
    ∃ last data, RV32Memory.run fetch Frame.sampleRam 564 prior = some ⟨⟨link &&& 0xfffffffe, last⟩, data⟩ ∧
      Live index last ∧ Frame.Represents data (address buf 2 0 kind index 0 0) ∧ Above prior.data data := by
  obtain ⟨ptr, layer, tree, tag, leaf, word2, word3⟩ := args
  have position := LeavesAll.position top
  obtain ⟨last, data, body, abi, output, above⟩ := LeavesEntry.invoke code Frame.stack_witness.2.2.1
    (LeavesEntry.witness regs top) prior pc rep (entry.stack.trans position.symm) ptr tree
  rw [layer, tree, tag, leaf, word2, word3] at output
  rw [position] at above
  rw [ra] at body
  refine ⟨last, data, body, ?_, output, above⟩
  · apply live entry
    intro reg keep
    rcases keep with rfl | rfl | ⟨lo, hi, _⟩
    · exact abi.2.2.2 _ (by decide)
    · exact abi.2.2.1
    · exact abi.2.2.2 _ (by simp [lo, hi])

end LeanKey.Machine.LeafAddress

#print axioms LeanKey.Machine.LeafAddress.live
#print axioms LeanKey.Machine.LeafAddress.invoke
