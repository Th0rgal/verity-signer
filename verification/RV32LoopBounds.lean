import verification.RV32LoopRegion

set_option autoImplicit false

namespace LeanKey.Machine.LoopBounds

open LeanNative LeanKey.Fast LaneDispatch

structure Safe (profile : ShortAbsorb.Profile) (allowed : RV32Memory.Writable) (regs : Frame.Regs) (delta : UInt32) : Prop where
  inside : regs 23 + delta < profile.src.len
  high : (regs 21 + delta) >>> 16 = 0
  read : allowed (regs 18 + delta) = true

theorem safe {profile : ShortAbsorb.Profile} {allowed : RV32Memory.Writable} (permits : Wipe.Permits allowed)
    {top lane : UInt32} {input : Buf} {mid : RV32Memory.Machine}
    (ready : LoopRead.Ready profile top lane input mid) (early : lane < LoopRegion.full profile)
    (offset : UInt32) (small : offset < 8) : Safe profile allowed mid.cpu.regs (8 + offset) := by
  obtain ⟨_, live, _⟩ := LoopRead.live ready
  obtain ⟨bound, read, _⟩ := LoopRegion.load permits ready early small
  refine ⟨?_, ?_, read⟩
  · rw [live.x23, LoopRegion.index]
    exact (LoopRegion.inside profile early small)
  · apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (UInt32.lt_iff_toNat_lt.mp bound)

theorem unchanged {profile : ShortAbsorb.Profile} {top lane : UInt32} {input : Buf} {mid : RV32Memory.Machine}
    (ready : LoopRead.Ready profile top lane input mid) (apart : LaneSweep.Apart top)
    {slot : UInt32} (small : slot ≤ 172) {offset : UInt32} (pos : offset < 8)
    (early : lane < LoopRegion.full profile) (data : RV32Memory.Bytes) (value : UInt32) :
    RV32Word.store data (top + slot) value (mid.cpu.regs 18 + (8 + offset)) =
      data (mid.cpu.regs 18 + (8 + offset)) := by
  obtain ⟨_, live, _⟩ := LoopRead.live ready
  rw [live.x18, UInt32.add_assoc, UInt32.add_assoc, LoopRegion.index]
  have fits : 700 + (8 * lane.toNat + offset.toNat) < arena := by
    have smallLane := UInt32.lt_of_lt_of_le early (LoopRegion.full_le profile)
    change lane.toNat < 9 at smallLane
    change offset.toNat < 8 at pos
    change _ < 65536; omega
  have below := Frame.arena_bound _ fits
  simp only [UInt32.ofNat_add, UInt32.ofNat_mul, UInt32.ofNat_toNat] at below
  exact LaneSweep.unchanged apart small below data value

end LeanKey.Machine.LoopBounds

#print axioms LeanKey.Machine.LoopBounds.safe
#print axioms LeanKey.Machine.LoopBounds.unchanged
