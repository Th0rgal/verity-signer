import verification.RV32InputGate
import verification.RV32LanePack
import verification.RV32XorFrame

set_option autoImplicit false

namespace LeanKey.Machine.InputSlots

open LeanNative InputGate

theorem values (regs : Frame.Regs) (data : RV32Memory.Bytes) (input : Fast.Buf) (lane : UInt32)
    (prior : LanePack.Values data (regs 2) input lane) :
    LanePack.Values (saved regs data) (regs 2) input lane := by
  simpa (disch := decide +kernel) only [LanePack.Values, saved, XorFrame.load_other] using prior

theorem slots (regs : Frame.Regs) (data : RV32Memory.Bytes) :
    let word := fun slot => RV32Word.load (saved regs data) (regs 2 + slot)
    word 76 = regs 27 ∧ word 116 = regs 25 ∧ word 120 = regs 22 ∧ word 52 = regs 19 := by
  dsimp only [saved]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (disch := decide +kernel) only [RV32Word.load_store, XorFrame.load_other]

/-- Byte 123 is the highest byte written by the four word stores. -/
theorem below (regs : Frame.Regs) (data : RV32Memory.Bytes) (addr : UInt32)
    (fits : (regs 2).toNat + 123 < 2 ^ 32) (lower : addr < regs 2) :
    saved regs data addr = data addr := by
  have different (k : UInt32) (small : k.toNat ≤ 123) : addr ≠ regs 2 + k := by
    intro eq
    rw [eq, UInt32.lt_iff_toNat_lt, UInt32.toNat_add] at lower
    omega
  unfold saved
  repeat' rw [RV32Word.store_other]
  all_goals
    try simp only [UInt32.add_assoc, UInt32.reduceAdd]
    exact different _ (by decide)

end LeanKey.Machine.InputSlots

#print axioms LeanKey.Machine.InputSlots.values
#print axioms LeanKey.Machine.InputSlots.slots
#print axioms LeanKey.Machine.InputSlots.below
