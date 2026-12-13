import verification.RV32FirstLane

set_option autoImplicit false

namespace LeanKey.Machine.LaneLoad

open LeanNative LeanNative.RV32Leaf LeanKey.Fast _root_.Spec.Fast

theorem source {data : RV32Memory.Bytes} {input : Buf} (rep : Frame.Represents data input)
    (lane part : UInt32) (active : lane < 17) (small : part < 8) :
    let addr := Wipe.base + UInt32.ofNat (8 * lane.toNat + part.toNat)
    (data addr).toUInt64 <<< (8 * part.toUInt64) =
      byte input lane part (UInt32.lt_trans active (by decide)) small := by
  have fits := UInt32.lt_trans active (by decide : (17 : UInt32) < 50)
  have inside : 8 * lane.toNat + part.toNat < arena := by
    change lane.toNat < 17 at active
    change part.toNat < 8 at small
    change _ < 65536
    omega
  dsimp only
  rw [rep _ inside, byte, uget_at, off fits small]

theorem first {profile : ShortAbsorb.Profile} {regs : Frame.Regs} {outputRegion : LeanKey.Fast.Region} {input : Buf}
    {final : RV32Memory.Machine} (reached : FirstLane.LoadedByte profile regs outputRegion input final) :
    (final.cpu.regs 10).toUInt64 =
      byte (zeroF input 0) 0 0 (by decide) (by decide) := by
  have rep := reached.2.2.1
  have loaded := source rep 0 0 (by decide) (by decide)
  have zero := rep 0 (by decide)
  rw [ZeroLanes.bytes] at zero
  change final.data Wipe.base = 0 at zero
  change (final.data Wipe.base).toUInt64 <<< 0 = _ at loaded
  rw [reached.2.1, ← loaded, zero]; rfl

end LeanKey.Machine.LaneLoad

#print axioms LeanKey.Machine.LaneLoad.source
#print axioms LeanKey.Machine.LaneLoad.first
