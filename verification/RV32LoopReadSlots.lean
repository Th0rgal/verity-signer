import verification.RV32LoopSweep
import verification.RV32LoopReadGate

set_option autoImplicit false

namespace LeanKey.Machine.LoopReadSlots

open LeanNative LeanKey.Fast

def before (top lane : UInt32) (input : Buf) (mid : RV32Memory.Machine) :=
  LoopSweep.indices.foldl (LoopSweep.spill top (LaneDispatch.bytes input lane))
    (LoopReadStart.saved mid.cpu.regs mid.data)

theorem before_eq (top lane : UInt32) (input : Buf) (mid : RV32Memory.Machine) :
    before top lane input mid =
      let byte := fun i => (LaneDispatch.bytes input lane i).toUInt32
      let data := LoopReadStart.saved mid.cpu.regs mid.data
      let data := RV32Word.store data (top + 96) (byte 3)
      let data := RV32Word.store data (top + 92) (byte 4)
      let data := RV32Word.store data (top + 88) (byte 5)
      let data := RV32Word.store data (top + 84) (byte 6)
      RV32Word.store data (top + 80) (byte 7) := rfl

theorem flag {profile : ShortAbsorb.Profile} {top lane : UInt32} {input : Buf} {mid : RV32Memory.Machine}
    (ready : LoopEntry.Ready profile top lane input mid) :
    RV32Word.load (before top lane input mid) (top + 52) = 1 := by
  obtain ⟨_, _, stack, _, _, _, _, _, _, _, _, _, _, one, _⟩ := ready
  simpa (disch := decide +kernel) only [before_eq, LoopReadStart.saved, stack, XorFrame.load_other]
    using one

def after (top lane : UInt32) (input : Buf) (mid : RV32Memory.Machine) :=
  RV32Word.store (before top lane input mid) (top + 116) (8 * (lane - 1))

theorem slots {profile : ShortAbsorb.Profile} {top lane : UInt32} {input : Buf} {mid : RV32Memory.Machine}
    (ready : LoopEntry.Ready profile top lane input mid) :
    let word := fun off => RV32Word.load (after top lane input mid) (top + off)
    let byte := fun i => (LaneDispatch.bytes input lane i).toUInt32
    let prior := 8 * (lane - 1)
    word 96 = byte 3 ∧ word 92 = byte 4 ∧ word 88 = byte 5 ∧ word 84 = byte 6 ∧ word 80 = byte 7 ∧
    word 100 = Wipe.base + (prior + 15) ∧ word 104 = lane - 17 ∧ word 108 = 120 - prior ∧
    word 112 = prior - profile.src.len ∧ word 116 = prior ∧ word 120 = profile.src.len ∧
    word 44 = Wipe.base ∧ word 48 = profile.tag.toUInt32 ∧ word 52 = 1 ∧ word 76 = 0 := by
  obtain ⟨_, _, stack, ptr, index, _, limit, _, _, _, offset, base, tag, one, zero, size⟩ := ready
  dsimp only at base tag one zero size ⊢
  simp (disch := decide +kernel) only [after, before_eq, LoopReadStart.saved, stack,
    XorFrame.load_other, RV32Word.load_store, ptr, index, limit, offset, base, tag, one, zero, size,
    and_self]

end LeanKey.Machine.LoopReadSlots

#print axioms LeanKey.Machine.LoopReadSlots.flag
#print axioms LeanKey.Machine.LoopReadSlots.before_eq
#print axioms LeanKey.Machine.LoopReadSlots.slots
