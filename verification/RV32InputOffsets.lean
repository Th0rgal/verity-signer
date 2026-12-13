import verification.RV32FiveBytes

set_option autoImplicit false

namespace LeanKey.Machine.InputOffsets

open LeanNative LeanKey.Fast LaneDispatch LaneSweep MoreReads

def Positions (data : RV32Memory.Bytes) (top offset : UInt32) : Prop :=
  RV32Word.load data (top + 108) = offset + 5 ∧ RV32Word.load data (top + 104) = offset + 6 ∧
  RV32Word.load data (top + 112) = offset + 7

theorem sweep (data : RV32Memory.Bytes) (top offset : UInt32) (source : UInt32 → UInt8) :
    Positions (parts.foldl (LaneSweep.write top offset source) data) top offset := by
  unfold Positions
  simp only [parts, List.foldl_cons, List.foldl_nil, LaneSweep.write, extra]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := decide +kernel) only [RV32Word.load_store, XorFrame.load_other]

def Saved (profile : ShortAbsorb.Profile) (data : RV32Memory.Bytes) (top : UInt32) : Prop :=
  Positions data top 0 ∧ RV32Word.load data (top + 116) = 0 ∧ RV32Word.load data (top + 120) = profile.src.len

theorem first {profile : ShortAbsorb.Profile} {regs : Frame.Regs} {outputRegion : LeanKey.Fast.Region} {input : Buf}
    {final : RV32Memory.Machine} (loaded : InputDispatch.Loaded profile regs outputRegion input final) :
    Saved profile final.data (sp regs) := by
  obtain ⟨_, _, _, _, prior, lane, saved, _⟩ := loaded
  obtain ⟨top, _, size, base, _⟩ := StateRead.live lane
  obtain ⟨_, _, _, _, initial, _, _, mem⟩ := lane
  have positions : Positions prior.data (sp regs) 0 := by rw [mem]; exact sweep _ _ _ _
  obtain ⟨_, pos, len, _⟩ := InputSlots.slots prior.cpu.regs prior.data
  rw [saved, ← top]
  refine ⟨?_, pos.trans base, len.trans size⟩
  rw [top]
  simpa (disch := decide +kernel) only [Positions, InputGate.saved, top, XorFrame.load_other]
    using positions

theorem third {profile : ShortAbsorb.Profile} {regs : Frame.Regs} {outputRegion : LeanKey.Fast.Region} {input : Buf}
    {final : RV32Memory.Machine} (read : ThirdRead.Triple profile regs outputRegion input final) :
    Saved profile final.data (sp regs) := by
  obtain ⟨_, _, _, _, _, _, mid, pair, _, saved⟩ := read
  have top := (ThirdRead.live pair).1
  obtain ⟨_, _, _, _, _, prior, loaded, same, _⟩ := pair
  have before := first loaded
  rw [← same] at before
  rw [saved]
  simpa (disch := decide +kernel) only [Saved, Positions, ThirdRead.saved, ThirdGate.saved,
    top, XorFrame.load_other] using before

theorem fifth_read {profile : ShortAbsorb.Profile} {regs : Frame.Regs} {outputRegion : LeanKey.Fast.Region} {input : Buf}
    {final : RV32Memory.Machine} (read : FiveBytes.Read profile regs outputRegion input final) :
    Saved profile final.data (sp regs) ∧ final.cpu.regs 2 = sp regs ∧ final.cpu.regs 21 = profile.src.off ∧
      final.cpu.regs 22 = profile.src.len := by
  obtain ⟨_, _, _, _, _, _, _, _, mid, triple, last, saved⟩ := read
  obtain ⟨top, src, size, _⟩ := FiveBytes.live triple
  have keep (reg : RV32Leaf.Reg) (ok : reg ≠ 8 ∧ reg ≠ 9 ∧ reg ≠ 1 ∧ reg ≠ 10 ∧ reg ≠ 11)
      (unchanged : reg ≠ 18) : fourth mid.cpu.regs mid.data reg = mid.cpu.regs reg := by
    rw [fourth, OptionalRead.kept _ _ _ _ _ _ _ ok]
    simp [FourthGate.registers, unchanged]
  have stack := (keep 2 (by decide) (by decide)).trans top
  rw [last, saved]
  constructor
  · simpa (disch := decide +kernel) only [Saved, Positions, FifthGate.saved, stack,
      XorFrame.load_other] using third triple
  · unfold fifth
    simp (disch := decide) only [OptionalRead.kept]
    exact ⟨stack, (keep 21 (by decide) (by decide)).trans src,
      (keep 22 (by decide) (by decide)).trans size⟩

end LeanKey.Machine.InputOffsets

#print axioms LeanKey.Machine.InputOffsets.sweep
#print axioms LeanKey.Machine.InputOffsets.first
#print axioms LeanKey.Machine.InputOffsets.third
#print axioms LeanKey.Machine.InputOffsets.fifth_read
