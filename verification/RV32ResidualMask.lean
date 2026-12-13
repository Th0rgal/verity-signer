import verification.RV32LoopPackValue
import verification.RV32LeafFinal

set_option autoImplicit false
namespace LeanKey.Machine.ResidualMask
open LeanKey.Fast

def slice : Region := Region.mk' 3880 8 (by decide) (by decide)

private theorem position {lane offset : UInt32} (active : lane < 17) (small : offset < 8) :
    (8 * lane + offset).toNat = 8 * lane.toNat + offset.toNat := by
  change lane.toNat < 17 at active
  change offset.toNat < 8 at small
  rw [UInt32.toNat_add, UInt32.toNat_mul]
  change (8 * lane.toNat % 4294967296 + offset.toNat) % 4294967296 = _
  rw [Nat.mod_eq_of_lt (by omega : 8 * lane.toNat < 4294967296), Nat.mod_eq_of_lt (by omega)]

private theorem sameByte (buf : Buf) {p : UInt32} (bound : p.toNat < 136) :
    inB buf slice 1 true 0 p = inB buf LeafFinal.src 1 true 680 p := by
  have index : (680+p).toNat = 680+p.toNat := by
    rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by change 680+p.toNat < 4294967296; omega)
  have inside : 680+p < LeafFinal.src.len ↔ p < slice.len := by
    change (680+p).toNat < 688 ↔ p.toNat < 8
    rw [index]
    change 680+p.toNat < 680+8 ↔ p.toNat < 8
    exact Nat.add_lt_add_iff_left
  have pad : 680+p = LeafFinal.src.len ↔ p = slice.len := by
    rw [← UInt32.toNat_inj, ← UInt32.toNat_inj (a := p), index]
    change 680+p.toNat = 680+8 ↔ p.toNat = 8
    exact Nat.add_left_cancel_iff
  simp only [inB, ↓reduceIte, UInt32.zero_add, pad]
  have read : rdz buf slice p = rdz buf LeafFinal.src (680+p) := by
    by_cases h : p < slice.len
    · rw [rdz, dite_eq_left h, rdz, dite_eq_left (inside.mpr h)]
      simp only [rd, ← UInt32.add_assoc]
      rfl
    · rw [rdz, dite_eq_right h, rdz, dite_eq_right (mt inside.mp h)]
  rw [read]

theorem lane (buf : Buf) {lane : UInt32} (active : lane < 17) :
    lw buf slice 1 true 0 lane = lw buf LeafFinal.src 1 true 680 lane := by
  have eq (k : UInt32) (small : k < 8) := sameByte buf (p := 8*lane+k) (by
    rw [position active small]
    change lane.toNat < 17 at active
    change k.toNat < 8 at small
    omega)
  simp (disch := decide) only [lw, eq]

theorem zero (buf : Buf) {lane : UInt32} (active : lane < 17) (positive : 0 < lane)
    (offset : UInt32) (small : offset < 8) : rdz buf slice (8 * lane + offset) = 0 := by
  apply dite_eq_right
  change ¬ (8 * lane + offset).toNat < 8
  rw [position active small]
  change 0 < lane.toNat at positive
  omega

theorem rejectWrongDomain (buf : Buf) :
    lw buf LeafFinal.src 1 true 680 1 ≠ lw buf LeafFinal.src 31 true 680 1 := by
  simp (disch := decide) only [lw, inB, rdz, dite_eq_right, ↓reduceIte]
  decide

theorem rejectMissingTerminator (buf : Buf) :
    lw buf LeafFinal.src 1 true 680 16 ≠ lw buf LeafFinal.src 1 false 680 16 := by
  simp (disch := decide) only [lw, inB, rdz, dite_eq_right, ↓reduceIte]
  decide

end LeanKey.Machine.ResidualMask
#print axioms LeanKey.Machine.ResidualMask.lane
#print axioms LeanKey.Machine.ResidualMask.zero
#print axioms LeanKey.Machine.ResidualMask.rejectWrongDomain
#print axioms LeanKey.Machine.ResidualMask.rejectMissingTerminator
