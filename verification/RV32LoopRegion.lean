import verification.RV32LoopRead

set_option autoImplicit false

namespace LeanKey.Machine.LoopRegion

open LeanNative LeanKey.Fast

theorem index (lane offset : UInt32) :
    8 * (lane - 1) + (8 + offset) = 8 * lane + offset := by
  rw [UInt32.mul_sub, UInt32.mul_one, ← UInt32.add_assoc, UInt32.sub_add_cancel]

theorem inside_iff {lane offset : UInt32} (active : lane < 17) (small : offset < 8) :
    8 * lane + offset < KeygenSponge.src.len ↔ lane < 9 := by
  change lane.toNat < 17 at active
  change offset.toNat < 8 at small
  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add, UInt32.toNat_mul]
  change (8 * lane.toNat % 4294967296 + offset.toNat) % 4294967296 < 72 ↔ lane.toNat < 9
  constructor <;> intro bound <;> omega

theorem zero (input : Buf) {lane offset : UInt32} (active : lane < 17) (late : ¬ lane < 9)
    (small : offset < 8) : rdz input KeygenSponge.src (8 * lane + offset) = 0 := by
  rw [rdz, dite_eq_right (mt (inside_iff active small).mp late)]

theorem load {allowed : RV32Memory.Writable} (permits : Wipe.Permits allowed)
    {top lane offset : UInt32} {input : Buf} {mid : RV32Memory.Machine}
    (ready : LoopRead.Ready top lane input mid) (early : lane < 9) (small : offset < 8) :
    let delta := 8 + offset
    let addr := mid.cpu.regs 18 + delta
    mid.cpu.regs 21 + delta < 65536 ∧ allowed addr = true ∧
      mid.data addr = rdz input KeygenSponge.src (8 * lane + offset) := by
  have active := UInt32.lt_trans early (by decide : (9 : UInt32) < 17)
  obtain ⟨_, live, _⟩ := LoopRead.live ready
  obtain ⟨_, _, _, rep⟩ := ready
  obtain ⟨_, below, can, value⟩ := RegionValue.read permits rep KeygenSponge.src rfl
    ((inside_iff active small).mpr early)
  dsimp only
  rw [live.x18, live.x21, UInt32.add_assoc Wipe.base, UInt32.add_assoc, index, UInt32.add_comm 700]
  exact ⟨below, can, value⟩

theorem boundary : (8 : UInt32) * 8 + 7 < KeygenSponge.src.len ∧
    ¬ (8 : UInt32) * 9 < KeygenSponge.src.len := by decide

end LeanKey.Machine.LoopRegion

#print axioms LeanKey.Machine.LoopRegion.index
#print axioms LeanKey.Machine.LoopRegion.inside_iff
#print axioms LeanKey.Machine.LoopRegion.zero
#print axioms LeanKey.Machine.LoopRegion.load
#print axioms LeanKey.Machine.LoopRegion.boundary
