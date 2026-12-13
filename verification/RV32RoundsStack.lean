import verification.RV32RoundsEntry

set_option autoImplicit false

namespace LeanKey.Machine.RoundsStack

open LeanNative

def sp (regs : Frame.Regs) : UInt32 := LaneDispatch.sp regs + 176 - 432

structure Stack (allowed : RV32Memory.Writable) (regs : Frame.Regs) : Prop where
  prior : EightBytes.Stack allowed regs
  words : ∀ i : Fin 108, RV32Memory.wordAllowed allowed (sp regs + UInt32.ofNat (4 * i.val)) = true
  apart : ∀ offset : UInt32, offset < 432 → Wipe.limit ≤ sp regs + offset

theorem stack_witness (regs : Frame.Regs) (top : regs 2 = 0x611ffff0) :
    Stack Frame.sampleRam regs := by
  have position : sp regs = 0x611ffdc0 := by
    simp [sp, LaneDispatch.sp, XorFrame.sp, FirstLane.caller, SpongeFrame.pushed,
      SpongeFrame.sp, Address.caller, KeygenFrame.pushed, KeygenFrame.sp,
      FinishFrame.pushed, FinishFrame.sp, top]
  refine ⟨EightBytes.stack_witness regs top, ?_, ?_⟩
  · rw [position]
    decide +kernel
  · intro offset small
    rw [position, UInt32.le_iff_toNat_le, UInt32.toNat_add]
    change offset.toNat < 432 at small
    change 1627455488 ≤ (1629486528 + offset.toNat) % 4294967296
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem unchanged {base slot addr : UInt32}
    (apart : ∀ offset : UInt32, offset < 432 → Wipe.limit ≤ base + offset)
    (small : slot ≤ 428) (below : addr < Wipe.limit) (data : RV32Memory.Bytes) (value : UInt32) :
    RV32Word.store data (base + slot) value addr = data addr := by
  have different (i : UInt32) (hi : i < 4) : addr ≠ base + slot + i := by
    have fits : slot + i < 432 := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add]
      change slot.toNat ≤ 428 at small
      change i.toNat < 4 at hi
      change (slot.toNat + i.toNat) % 4294967296 < 432
      omega
    rw [UInt32.add_assoc]
    exact UInt32.ne_of_lt (UInt32.lt_of_lt_of_le below (apart _ fits))
  apply RV32Word.store_other
  · simpa only [UInt32.add_zero] using different 0 (by decide)
  all_goals exact different _ (by decide)

end LeanKey.Machine.RoundsStack

#print axioms LeanKey.Machine.RoundsStack.stack_witness
#print axioms LeanKey.Machine.RoundsStack.unchanged
