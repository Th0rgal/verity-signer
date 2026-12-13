import verification.RV32RoundsEntry
import verification.RV32RoundsStack

set_option autoImplicit false

namespace LeanKey.Machine.RoundsSaves

open LeanNative LeanKey.Fast RoundsStack

def Saved (top : UInt32) (data : RV32Memory.Bytes) (caller : Frame.Regs) : Prop :=
  let word := fun off => RV32Word.load data (top + off)
  word 428 = caller 1 ∧ word 424 = caller 8 ∧ word 420 = caller 9 ∧
  word 416 = caller 18 ∧ word 412 = caller 19 ∧ word 408 = caller 20 ∧
  word 404 = caller 21 ∧ word 400 = caller 22 ∧ word 396 = caller 23 ∧
  word 392 = caller 24 ∧ word 388 = caller 25 ∧ word 384 = caller 26 ∧ word 380 = caller 27

theorem ofIntact {caller : Frame.Regs} {data : RV32Memory.Bytes}
    (intact : XorFrame.Intact caller data) : Saved (caller 2 - 432) data caller := by
  simpa only [Saved, XorFrame.Intact, XorFrame.sp, UInt32.sub_eq_add_neg,
    show -(432 : UInt32) = 0xfffffe50 by decide, UInt32.add_assoc, UInt32.reduceAdd]
    using intact

theorem entry {regs : Frame.Regs} {outputRegion : Region} {input : Buf} {mid : RV32Memory.Machine}
    (ready : RoundsEntry.Ready regs outputRegion input mid) :
    ∃ prior, Absorbed.AtRounds regs outputRegion input prior ∧
      mid.data = XorFrame.saved prior.cpu.regs prior.data ∧
      Saved (sp regs) mid.data prior.cpu.regs ∧ prior.cpu.regs 1 = 0x600657ea := by
  obtain ⟨_, _, _, _, _, _, _, prior, called, stored, intact⟩ := ready
  have saves := ofIntact intact
  rw [called.2.2.1] at saves
  exact ⟨prior, called, stored, saves, called.2.1⟩

theorem preserve {top : UInt32} {before after : RV32Memory.Bytes} {caller : Frame.Regs}
    (saved : Saved top before caller)
    (same : ∀ off : UInt32, 380 ≤ off → off ≤ 428 →
      RV32Word.load after (top + off) = RV32Word.load before (top + off)) :
    Saved top after caller := by
  simpa (disch := decide) only [Saved, same] using saved

end LeanKey.Machine.RoundsSaves

#print axioms LeanKey.Machine.RoundsSaves.ofIntact
#print axioms LeanKey.Machine.RoundsSaves.entry
#print axioms LeanKey.Machine.RoundsSaves.preserve
