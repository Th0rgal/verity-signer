import verification.RV32WriteLane

set_option autoImplicit false

namespace LeanKey.Machine.LoopSlots

open LeanNative LeanKey.Fast LaneDispatch LaneSweep

private theorem spills {profile : ShortAbsorb.Profile} {regs : Frame.Regs} {outputRegion : LeanKey.Fast.Region} {input : Buf}
    {mid : RV32Memory.Machine} (lane : LoadedLane profile regs outputRegion input mid) :
    RV32Word.load mid.data (sp regs + 100) = 0 ∧ RV32Word.load mid.data (sp regs + 48) = profile.tag.toUInt32 := by
  obtain ⟨_, _, _, _, initial, first, _, memory⟩ := lane
  obtain ⟨_, _, _, prior, indexed, _, firstMem⟩ := first
  obtain ⟨_, _, _, _, top, before, atXor, index, spill⟩ := indexed
  change prior.cpu.regs 2 = sp regs at top
  have frame : XorFrame.sp before.cpu.regs = sp regs := by rw [← top, index]; rfl
  obtain ⟨_, _, _, tag, _, _, _, laneZero⟩ := atXor.2.1
  rw [memory]
  simp only [parts, List.foldl_cons, List.foldl_nil, LaneSweep.write, extra]
  simp (disch := decide +kernel) only [XorFrame.load_other, firstMem, LaneLoad.saved, top]
  rw [spill]
  simp (disch := decide +kernel) only [FirstLane.spilled, XorSetup.saved, XorFrame.pushed,
    ↓reduceIte, frame, XorFrame.load_other, RV32Word.load_store, tag, laneZero]
  exact ⟨rfl, rfl⟩

theorem put_word {top addr slot : UInt32} (apart : Apart top) (small : slot ≤ 172)
    (below : addr < Wipe.limit) (data : RV32Memory.Bytes) (byte : UInt8) :
    RV32Word.load (RV32Memory.put data addr byte) (top + slot) = RV32Word.load data (top + slot) := by
  have same := apart_byte apart small below
  apply RV32Word.load_congr
  · have diff : top + slot ≠ addr := Ne.symm (by simpa using same 0 (by decide))
    simp [RV32Memory.put, diff]
  all_goals exact ite_eq_right (Ne.symm (same _ (by decide)))

/-- After the lane store, the words at frame offsets 100, 120, 48, 52 and 76
hold 0, the source length, the domain tag, 1 and 0, provided the frame is apart from the arena. -/
theorem live {profile : ShortAbsorb.Profile} {regs : Frame.Regs} {outputRegion : LeanKey.Fast.Region} {input : Buf}
    {final : RV32Memory.Machine} (stored : WriteLane.Stored profile regs outputRegion input final)
    (apart : LaneSweep.Apart (LaneDispatch.sp regs)) :
    RV32Word.load final.data (LaneDispatch.sp regs + 100) = 0 ∧
    RV32Word.load final.data (LaneDispatch.sp regs + 120) = profile.src.len ∧
    RV32Word.load final.data (LaneDispatch.sp regs + 48) = profile.tag.toUInt32 ∧
    RV32Word.load final.data (LaneDispatch.sp regs + 52) = 1 ∧
    RV32Word.load final.data (LaneDispatch.sp regs + 76) = 0 := by
  obtain ⟨_, _, mid, computed, _, written⟩ := stored
  rw [written]
  simp (disch := decide) only [StoreValue.written, put_word apart]
  obtain ⟨_, _, _, packed, pack, mx, _⟩ := computed
  obtain ⟨_, _, _, _, padded, ready, mp, _⟩ := pack
  obtain ⟨_, _, eight, read, mh, _⟩ := ready
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, six, sixth, _, m8⟩ := read
  obtain ⟨_, _, _, _, _, _, _, _, _, sp6, _, _, _, five, fifth, _, m6⟩ := sixth
  have sp5 := (InputOffsets.fifth_read fifth).2.1
  obtain ⟨_, _, _, _, _, _, _, _, three, triple, _, m5⟩ := fifth
  have sp3 := (FiveBytes.live triple).1
  have sp4 : MoreReads.fourth three.cpu.regs three.data 2 = sp regs :=
    (OptionalRead.kept _ _ _ _ _ _ _ (by decide)).trans sp3
  obtain ⟨_, _, _, _, _, _, two, pair, _, m3⟩ := triple
  have sp2 := (ThirdRead.live pair).1
  obtain ⟨_, _, _, _, _, one, loaded, m2, _⟩ := pair
  obtain ⟨_, _, _, _, start, lane, m1, _⟩ := loaded
  obtain ⟨top, _, size, _, flag, zero, _⟩ := StateRead.live lane
  obtain ⟨counter, tag⟩ := spills lane
  rw [mx, mp, mh, m8]
  simp (disch := decide +kernel) only [SeventhGate.saved, sp6, XorFrame.load_other]
  simp (disch := decide +kernel) only [m6, SixthGate.saved, sp5, XorFrame.load_other]
  simp (disch := decide +kernel) only [m5, FifthGate.saved, sp4, XorFrame.load_other]
  simp (disch := decide +kernel) only [m3, ThirdRead.saved, ThirdGate.saved, sp2, XorFrame.load_other]
  simp (disch := decide +kernel) only [m2, m1, InputGate.saved, top, XorFrame.load_other, RV32Word.load_store]
  exact ⟨counter, size, tag, flag, zero⟩

end LeanKey.Machine.LoopSlots

#print axioms LeanKey.Machine.LoopSlots.live
#print axioms LeanKey.Machine.LoopSlots.put_word
