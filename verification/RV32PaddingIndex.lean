import verification.RV32EightBytes

set_option autoImplicit false

namespace LeanKey.Machine.PaddingIndex

open LeanNative LeanKey.Fast LeanKey.Upstream

theorem live {profile : ShortAbsorb.Profile} {regs : Frame.Regs} {outputRegion : LeanKey.Fast.Region} {input : Buf}
    {final : RV32Memory.Machine} (read : EightBytes.Read profile regs outputRegion input final) :
    final.cpu.regs 27 = 0 ∧ RV32Word.load final.data (LaneDispatch.sp regs + 120) = profile.src.len := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, six, sixth, r8, memory⟩ := read
  obtain ⟨_, _, _, _, _, _, _, _, _, top, _, _, slots, five, fifth, r6, _⟩ := sixth
  constructor
  · obtain ⟨_, _, _, _, _, _, _, _, three, triple, r5, _⟩ := fifth
    obtain ⟨_, _, _, _, _, _, two, pair, r3, _⟩ := triple
    obtain ⟨_, _, _, _, _, one, loaded, _, r2⟩ := pair
    obtain ⟨_, _, _, _, start, lane, _, r1⟩ := loaded
    obtain ⟨_, _, _, base, _, index, _⟩ := StateRead.live lane
    have first : one.cpu.regs 27 = 0 := by
      rw [r1]
      change start.cpu.regs 27 + start.cpu.regs 25 = 0
      rw [index, base]; rfl
    have second : two.cpu.regs 27 = 0 := by
      rw [r2, SecondRead.result]; split <;> exact first
    have third : three.cpu.regs 27 = 0 := by
      rw [r3, ThirdRead.result]; split <;> exact second
    have fourth : MoreReads.fourth three.cpu.regs three.data 27 = 0 := by
      unfold MoreReads.fourth OptionalRead.result
      split <;> exact third
    have fifthIndex : five.cpu.regs 27 = 0 := by
      rw [r5, MoreReads.fifth, OptionalRead.result]; split <;> exact fourth
    rw [r8]
    change six.cpu.regs 27 = 0
    rw [r6]
    exact fifthIndex
  · simpa (disch := decide +kernel) only [memory, SeventhGate.saved, top, XorFrame.load_other]
      using slots.2.2

end LeanKey.Machine.PaddingIndex

#print axioms LeanKey.Machine.PaddingIndex.live
