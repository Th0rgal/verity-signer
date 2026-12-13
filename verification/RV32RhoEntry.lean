import verification.RV32RhoSaved
import verification.RV32RhoIndex
import verification.RV32RhoStart
import verification.RV32ThetaWrite

set_option autoImplicit false

namespace LeanKey.Machine.RhoEntry

open LeanNative LeanNative.RV32Leaf LeanKey.Fast RoundsStack RoundsStart

theorem outside (live : Frame.Regs) (data : RV32Memory.Bytes) (addr : UInt32) (high : Wipe.limit ≤ addr) :
    ThetaStores.saved live data addr = data addr := by
  have different (offset : UInt32) (bound : Wipe.base + offset < Wipe.limit) :
      addr ≠ Wipe.base + offset := Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le bound high))
  simp (disch := decide) only [ThetaStores.saved, RV32Memory.put, different, ↓reduceIte]

theorem multiplier {allowed : RV32Memory.Writable} {regs : Frame.Regs} (stack : Stack allowed regs)
    {input : Buf} {mid : RV32Memory.Machine} (ready : ThetaWrite.Ready regs input mid) :
    RV32Word.load mid.data (sp regs + 372) = 0xcccccccd := by
  obtain ⟨_, _, _, _, _, _, prior, parity, saved, _⟩ := ready
  rw [saved, ← RhoSaved.parity parity]
  apply RV32Word.load_congr <;> apply outside
  all_goals try rw [UInt32.add_assoc]
  all_goals exact stack.apart _ (by decide)

theorem indices (live : Frame.Regs) (data : RV32Memory.Bytes)
    (word : RV32Word.load data (live 2 + 372) = 0xcccccccd) :
    let final := RhoStart.registers live data
    final 20 = (live 23 / 5) * 40 ∧ final 9 = (live 25 / 5) * 40 ∧
    8 * live 23 + final 22 = 8 * (live 23 % 5) ∧ 8 * live 25 + final 8 = 8 * (live 25 % 5) := by
  simp only [RhoStart.registers, word]
  exact ⟨congrArg (· * 40) (RhoIndex.quotient _), congrArg (· * 40) (RhoIndex.quotient _),
    RhoIndex.remainder _, RhoIndex.remainder _⟩

end LeanKey.Machine.RhoEntry

#print axioms LeanKey.Machine.RhoEntry.outside
#print axioms LeanKey.Machine.RhoEntry.multiplier
#print axioms LeanKey.Machine.RhoEntry.indices
