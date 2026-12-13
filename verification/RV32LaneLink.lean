import verification.RV32WriteLane

set_option autoImplicit false

namespace LeanKey.Machine.LaneLink

open LeanNative LeanKey.Fast LaneDispatch LaneSweep

inductive Slot where | link | dst | len

def offset : Slot → UInt32
  | .link => 172
  | .dst => 160
  | .len => 136

def expected (outputRegion : Region) : Slot → UInt32
  | .link => 0x600657e0
  | .dst => outputRegion.off
  | .len => outputRegion.len

private theorem swept (slot : Slot) {profile : ShortAbsorb.Profile} {regs : Frame.Regs} {outputRegion : LeanKey.Fast.Region} {input : Buf}
    {mid : RV32Memory.Machine} (lane : LoadedLane profile regs outputRegion input mid) :
    RV32Word.load mid.data (sp regs + offset slot) = expected outputRegion slot := by
  obtain ⟨_, _, _, _, initial, first, _, memory⟩ := lane
  obtain ⟨_, _, _, prior, indexed, _, firstMem⟩ := first
  obtain ⟨_, _, _, _, top, frame, atXor, _, spill⟩ := indexed
  obtain ⟨_, args, _, position, dst, len⟩ := atXor
  have same : XorFrame.sp frame.cpu.regs = sp regs := by
    unfold XorFrame.sp
    rw [position]; rfl
  change prior.cpu.regs 2 = sp regs at top
  rw [memory]
  simp only [parts, List.foldl_cons, List.foldl_nil, LaneSweep.write, extra]
  simp (disch := (cases slot <;> decide +kernel)) only [firstMem, LaneLoad.saved, top, XorFrame.load_other,
    spill, FirstLane.spilled, XorSetup.saved, XorFrame.pushed, ↓reduceIte, same]
  rw [← same]
  obtain ⟨link, _, _, dest, _, _, _, _, _, size, _⟩ := XorFrame.saved_intact frame.cpu.regs _
  cases slot with
  | link => exact link.trans args.1
  | dst => exact dest.trans dst
  | len => exact size.trans len

theorem computed (slot : Slot) {profile : ShortAbsorb.Profile} {regs : Frame.Regs} {outputRegion : LeanKey.Fast.Region} {input : Buf}
    {final : RV32Memory.Machine} (computed : XorValue.Computed profile regs outputRegion input final) :
    RV32Word.load final.data (sp regs + offset slot) = expected outputRegion slot := by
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
  simp (disch := (cases slot <;> decide +kernel)) only [SeventhGate.saved, sp6, XorFrame.load_other]
  simp (disch := (cases slot <;> decide +kernel)) only [m6, SixthGate.saved, sp5, XorFrame.load_other]
  simp (disch := (cases slot <;> decide +kernel)) only [m5, FifthGate.saved, sp4, XorFrame.load_other]
  simp (disch := (cases slot <;> decide +kernel)) only [m3, ThirdRead.saved, ThirdGate.saved, sp2, XorFrame.load_other]
  simp (disch := (cases slot <;> decide +kernel)) only [m2, m1, InputGate.saved, top, XorFrame.load_other]
  exact swept slot lane

theorem saved (slot : Slot) {profile : ShortAbsorb.Profile} {regs : Frame.Regs} {outputRegion : LeanKey.Fast.Region} {input : Buf}
    {mid : RV32Memory.Machine} (stored : WriteLane.Stored profile regs outputRegion input mid)
    (apart : LaneSweep.Apart (sp regs)) :
    RV32Word.load mid.data (sp regs + offset slot) = expected outputRegion slot := by
  obtain ⟨_, _, prior, witness, _, memory⟩ := stored
  have keep (m : RV32Memory.Bytes) (k : UInt32) (b : UInt8) (below : Wipe.base + k < Wipe.limit) :
      RV32Word.load (RV32Memory.put m (Wipe.base + k) b) (sp regs + offset slot) =
      RV32Word.load m (sp regs + offset slot) := by
    have same := LaneSweep.apart_byte apart (slot := offset slot) (by cases slot <;> decide) below
    apply RV32Word.load_congr
    · have diff := Ne.symm (same 0 (by decide))
      rw [UInt32.add_zero] at diff
      exact ite_eq_right diff
    all_goals exact ite_eq_right (Ne.symm (same _ (by decide)))
  rw [memory]
  simpa (disch := decide) only [StoreValue.written, keep] using
    (computed slot witness : RV32Word.load prior.data (sp regs + offset slot) = expected outputRegion slot)

end LeanKey.Machine.LaneLink

#print axioms LeanKey.Machine.LaneLink.computed
#print axioms LeanKey.Machine.LaneLink.saved
