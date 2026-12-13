import verification.RV32Complete
import verification.RV32RegionRead
import Spec.Fast.Frame

set_option autoImplicit false

namespace LeanKey.Machine.RegionValue

open LeanNative LeanNative.RV32Leaf LeanKey.Fast _root_.Spec.Fast

theorem read {allowed : RV32Memory.Writable} (permits : Wipe.Permits allowed)
    {data : RV32Memory.Bytes} {input : Buf} (rep : Frame.Represents data input)
    (region : Region) {index offset : UInt32} (off : offset = region.off)
    (inside : index < region.len) :
    let sum := index + offset
    sum.toNat = region.off.toNat + index.toNat ∧ sum < 65536 ∧
      allowed (Wipe.base + sum) = true ∧ data (Wipe.base + sum) = rdz input region index := by
  subst offset
  let pos := region.off.toNat + index.toNat
  have fits : pos < arena := Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left (UInt32.lt_iff_toNat_lt.mp inside) _) region.fits
  have bound : pos < 65536 := fits
  have low : Wipe.base ≤ Wipe.base + UInt32.ofNat pos := by
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_add, UInt32.toNat_ofNat']
    change 1627389952 ≤ (1627389952 + pos % 4294967296) % 4294967296
    omega
  have sum : index + region.off = UInt32.ofNat pos := by
    simp only [pos, UInt32.ofNat_add, UInt32.ofNat_toNat, UInt32.add_comm]
  dsimp only
  rw [sum, UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  refine ⟨rfl, bound, permits _ low (Frame.arena_bound pos fits), ?_⟩
  rw [rep pos fits, rdz, dite_eq_left inside, rd_at]

theorem refines {fetch : Fetch} {pc trap : UInt32} {src tmp out : Reg}
    (code : RegionRead.Code fetch pc src tmp out trap)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) (regs : Frame.Regs) {data : RV32Memory.Bytes} {input : Buf}
    (rep : Frame.Represents data input) (region : Region) (off : regs 21 = region.off)
    (inside : regs src < region.len) :
    let last := RegionRead.registers regs data pc src tmp out
    RV32Memory.run fetch allowed 15 ⟨⟨pc, regs⟩, data⟩ = some ⟨⟨pc + 38, last⟩, data⟩ ∧
      last out = (rdz input region (regs src)).toUInt32 := by
  obtain ⟨_, bound, readable, value⟩ := read permits rep region off inside
  exact ⟨RegionRead.run code runtime regs data allowed bound readable, by simp [RegionRead.registers, RegionRead.result, value]⟩

end LeanKey.Machine.RegionValue

#print axioms LeanKey.Machine.RegionValue.read
#print axioms LeanKey.Machine.RegionValue.refines
