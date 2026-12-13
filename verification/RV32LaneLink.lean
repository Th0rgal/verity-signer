import verification.RV32WriteLane

set_option autoImplicit false

namespace LeanKey.Machine.LaneLink

open LeanNative LeanKey.Fast LaneDispatch LaneSweep

private theorem swept {regs : Frame.Regs} {data : RV32Memory.Bytes} {input : Buf}
    {mid : RV32Memory.Machine} (lane : LoadedLane regs data input mid) :
    RV32Word.load mid.data (sp regs + 172) = 0x600657e0 := by
  obtain ⟨_, _, _, _, initial, first, _, memory⟩ := lane
  obtain ⟨_, _, _, prior, indexed, _, firstMem⟩ := first
  obtain ⟨_, _, _, _, top, frame, atXor, _, spill⟩ := indexed
  obtain ⟨_, args, _, middle, before, _, entered, _, kept, live, _⟩ := atXor
  have same : XorFrame.sp frame.cpu.regs = sp regs := by
    unfold XorFrame.sp
    rw [live.1, SpongeFrame.sp, kept 2 (by decide), entered.2.2.1]; rfl
  change prior.cpu.regs 2 = sp regs at top
  rw [memory]
  simp only [parts, List.foldl_cons, List.foldl_nil, LaneSweep.write, extra]
  simp (disch := decide +kernel) only [firstMem, LaneLoad.saved, top, XorFrame.load_other,
    spill, FirstLane.spilled, XorSetup.saved, XorFrame.pushed, ↓reduceIte, same]
  rw [← same]
  exact (XorFrame.saved_intact _ _).1.trans args.1

theorem computed {regs : Frame.Regs} {data : RV32Memory.Bytes} {input : Buf}
    {final : RV32Memory.Machine} (computed : XorValue.Computed regs data input final) :
    RV32Word.load final.data (sp regs + 172) = 0x600657e0 := by
  obtain ⟨_, _, _, packed, pack, mx, rx⟩ := computed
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
  have top := (StateRead.live lane).1
  rw [mx, mp, mh, m8]
  simp (disch := decide +kernel) only [SeventhGate.saved, sp6, XorFrame.load_other]
  simp (disch := decide +kernel) only [m6, SixthGate.saved, sp5, XorFrame.load_other]
  simp (disch := decide +kernel) only [m5, FifthGate.saved, sp4, XorFrame.load_other]
  simp (disch := decide +kernel) only [m3, ThirdRead.saved, ThirdGate.saved, sp2, XorFrame.load_other]
  simp (disch := decide +kernel) only [m2, m1, InputGate.saved, top, XorFrame.load_other]
  exact swept lane

theorem saved {regs : Frame.Regs} {data : RV32Memory.Bytes} {input : Buf}
    {mid : RV32Memory.Machine} (stored : WriteLane.Stored regs data input mid)
    (apart : LaneSweep.Apart (sp regs)) :
    RV32Word.load mid.data (sp regs + 172) = 0x600657e0 := by
  obtain ⟨_, _, prior, witness, _, memory⟩ := stored
  have keep (m : RV32Memory.Bytes) (k : UInt32) (b : UInt8) (below : Wipe.base + k < Wipe.limit) :
      RV32Word.load (RV32Memory.put m (Wipe.base + k) b) (sp regs + 172) =
      RV32Word.load m (sp regs + 172) := by
    have same := LaneSweep.apart_byte apart (slot := 172) (by decide) below
    apply RV32Word.load_congr
    · have diff := Ne.symm (same 0 (by decide))
      rw [UInt32.add_zero] at diff
      exact ite_eq_right diff
    all_goals exact ite_eq_right (Ne.symm (same _ (by decide)))
  rw [memory]
  simpa (disch := decide) only [StoreValue.written, keep] using
    (computed witness : RV32Word.load prior.data (sp regs + 172) = 0x600657e0)

end LeanKey.Machine.LaneLink

#print axioms LeanKey.Machine.LaneLink.computed
#print axioms LeanKey.Machine.LaneLink.saved
