import verification.RV32XorValue

set_option autoImplicit false

namespace LeanKey.Machine.LanePointers

open LeanNative LeanKey.Fast LaneDispatch LaneSweep

def Saved (data : RV32Memory.Bytes) (sp : UInt32) : Prop :=
  RV32Word.load data (sp + 96) = Wipe.base + 0 ∧
  RV32Word.load data (sp + 92) = Wipe.base + 1 ∧
  RV32Word.load data (sp + 88) = Wipe.base + 2 ∧
  RV32Word.load data (sp + 84) = Wipe.base + 3 ∧
  RV32Word.load data (sp + 80) = Wipe.base + 4 ∧
  RV32Word.load data (sp + 72) = Wipe.base + 5 ∧
  RV32Word.load data (sp + 68) = Wipe.base + 6 ∧
  RV32Word.load data (sp + 64) = Wipe.base + 7

private theorem swept {profile : ShortAbsorb.Profile} {regs : Frame.Regs} {outputRegion : LeanKey.Fast.Region} {input : Buf}
    {mid : RV32Memory.Machine} (lane : LoadedLane profile regs outputRegion input mid) : Saved mid.data (sp regs) := by
  obtain ⟨_, _, _, _, initial, first, _, memory⟩ := lane
  obtain ⟨_, _, _, prior, indexed, _, firstMem⟩ := first
  have top : prior.cpu.regs 2 = sp regs := indexed.2.2.2.2.1
  rw [memory]
  unfold Saved
  simp only [parts, List.foldl_cons, List.foldl_nil, LaneSweep.write, extra]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := decide +kernel) only [firstMem, LaneLoad.saved, top, XorFrame.load_other,
      RV32Word.load_store, UInt32.zero_add, UInt32.add_zero]

theorem live {profile : ShortAbsorb.Profile} {regs : Frame.Regs} {outputRegion : LeanKey.Fast.Region} {input : Buf}
    {final : RV32Memory.Machine} (computed : XorValue.Computed profile regs outputRegion input final) :
    final.cpu.regs 2 = LaneDispatch.sp regs ∧ Saved final.data (LaneDispatch.sp regs) := by
  obtain ⟨_, _, _, packed, pack, mx, rx⟩ := computed
  constructor
  · rw [rx]
    exact XorValue.stack_pointer pack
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
  unfold Saved
  simp (disch := decide +kernel) only [SeventhGate.saved, sp6, XorFrame.load_other]
  simp (disch := decide +kernel) only [m6, SixthGate.saved, sp5, XorFrame.load_other]
  simp (disch := decide +kernel) only [m5, FifthGate.saved, sp4, XorFrame.load_other]
  simp (disch := decide +kernel) only [m3, ThirdRead.saved, ThirdGate.saved, sp2, XorFrame.load_other]
  simp (disch := decide +kernel) only [m2, m1, InputGate.saved, top, XorFrame.load_other]
  exact swept lane

end LeanKey.Machine.LanePointers

#print axioms LeanKey.Machine.LanePointers.live
