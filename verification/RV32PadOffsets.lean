import verification.RV32PadValue

set_option autoImplicit false

namespace LeanKey.Machine.PadOffsets

open LeanNative LeanKey.Fast LeanKey.Upstream LaneDispatch MoreReads

theorem live {profile : ShortAbsorb.Profile} {regs : Frame.Regs} {outputRegion : LeanKey.Fast.Region} {input : Buf}
    {final : RV32Memory.Machine} (ready : PadValue.Ready profile regs outputRegion input final) :
    RV32Word.load final.data (LaneDispatch.sp regs + 16) = 1 ∧ final.cpu.regs 26 = 2 ∧
    final.cpu.regs 18 = 3 ∧ final.cpu.regs 23 = 4 ∧ final.cpu.regs 19 = 5 ∧
    final.cpu.regs 24 = 6 ∧ final.cpu.regs 20 = 7 ∧
    RV32Word.load final.data (LaneDispatch.sp regs + 112) = 7 := by
  obtain ⟨_, _, eight, read, mem, head⟩ := ready
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, six, sixth, r8, m8⟩ := read
  obtain ⟨_, _, _, _, _, _, _, _, _, sp6, base6, _, slots6, five, fifthRead, r6, m6⟩ := sixth
  obtain ⟨slots5, sp5, _⟩ := InputOffsets.fifth_read fifthRead
  obtain ⟨_, _, _, _, _, _, _, _, three, triple, r5, m5⟩ := fifthRead
  obtain ⟨sp3, _, _, base3, offset3, offset4⟩ := FiveBytes.live triple
  obtain ⟨_, _, _, _, _, _, two, pair, r3, m3⟩ := triple
  obtain ⟨sp2, _, _, base2, offset2, _⟩ := ThirdRead.live pair
  obtain ⟨_, _, _, _, _, one, loaded, _, r2⟩ := pair
  obtain ⟨_, _, _, _, start, lane, _, r1⟩ := loaded
  obtain ⟨_, _, _, base, _, _, offset1, _⟩ := StateRead.live lane
  have first : two.cpu.regs 18 = 1 := by
    rw [r2, SecondRead.result, r1]
    split <;> change start.cpu.regs 18 + start.cpu.regs 25 = 1 <;> rw [offset1, base] <;> rfl
  have second : three.cpu.regs 26 = 2 := by
    rw [r3, ThirdRead.result]
    split <;> change two.cpu.regs 26 + two.cpu.regs 25 = 2 <;> rw [offset2, base2] <;> rfl
  have sp4 : fourth three.cpu.regs three.data 2 = sp regs :=
    (OptionalRead.kept _ _ _ _ _ _ _ (by decide)).trans sp3
  have early : five.cpu.regs 26 = 2 ∧ five.cpu.regs 18 = 3 ∧ five.cpu.regs 23 = 4 := by
    rw [r5]
    simp (disch := decide) only [fifth, fourth, OptionalRead.kept, FifthGate.registers,
      FourthGate.registers, ite_true, second, base3, offset3, offset4]
    decide
  have at16 := (ThirdRead.slots two.cpu.regs two.data (rdz (state input) profile.src 2)).2
  rw [← m3, sp2, first] at at16
  have at5 : six.cpu.regs 19 = 5 := by
    rw [r6]
    change RV32Word.load five.data (five.cpu.regs 2 + 108) +
      RV32Word.load five.data (five.cpu.regs 2 + 116) = 5
    rw [sp5, slots5.1.1, slots5.2.1]; rfl
  have slots8 : InputOffsets.Saved profile eight.data (sp regs) := by
    simpa (disch := decide +kernel) only [m8, SeventhGate.saved, sp6, InputOffsets.Saved,
      InputOffsets.Positions, XorFrame.load_other] using slots6
  rw [head, mem]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, slots8.1.2.2⟩
  · rw [m8, m6, m5]
    simpa (disch := decide +kernel) only [SeventhGate.saved, SixthGate.saved, FifthGate.saved,
      sp6, sp5, sp4, XorFrame.load_other] using at16
  · rw [r8, r6]; exact early.1
  · rw [r8, r6]; exact early.2.1
  · rw [r8, r6]; exact early.2.2
  · rw [r8]; exact at5
  · rw [r8]
    change RV32Word.load six.data (six.cpu.regs 2 + 104) + six.cpu.regs 25 = 6
    rw [sp6, slots6.1.2.1, base6]; rfl
  · rw [r8]
    change RV32Word.load (SeventhGate.saved six.cpu.regs six.data) (six.cpu.regs 2 + 116) +
      RV32Word.load (SeventhGate.saved six.cpu.regs six.data) (six.cpu.regs 2 + 112) = 7
    rw [← m8, sp6, slots8.2.1, slots8.1.2.2]; rfl

end LeanKey.Machine.PadOffsets

#print axioms LeanKey.Machine.PadOffsets.live
