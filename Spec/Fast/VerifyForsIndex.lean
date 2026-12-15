import Spec.Fast.Index

namespace Spec.Fast

open LeanKey.Fast

theorem verifyFors_number (column selected height : UInt32) (col : column < 16)
    (sel : selected < 1024) (level : height ≤ 10) :
    ((column * 1024 + selected) >>> height).toNat =
      column.toNat * 2 ^ (LeanKey.A - height.toNat) + selected.toNat / 2 ^ height.toNat := by
  have limit : height.toNat ≤ 10 := UInt32.le_iff_toNat_le.mp level
  have packed : (column * 1024 + selected).toNat = column.toNat * 1024 + selected.toNat := by
    rw [UInt32.toNat_add, UInt32.toNat_mul]
    simp only [UInt32.lt_iff_toNat_lt, UInt32.reduceToNat] at col sel ⊢
    omega
  have factor : column.toNat * 1024 =
      2 ^ height.toNat * (column.toNat * 2 ^ (10 - height.toNat)) := by
    rw [Nat.mul_left_comm, ← Nat.pow_add, Nat.add_sub_of_le limit]
  rw [LeanKey.A, UInt32.toNat_shiftRight, packed, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : height.toNat < 32), factor, Nat.mul_add_div (Nat.pow_pos (by decide))]

theorem verifyFors_even (selected height : UInt32) (level : height < 10) :
    ((selected >>> height) &&& 1) = 0 ↔ selected.toNat / 2 ^ height.toNat % 2 = 0 := by
  have limit : height.toNat < 10 := UInt32.lt_iff_toNat_lt.mp level
  rw [← UInt32.toNat_inj, low_bits _ 1 1 rfl, UInt32.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : height.toNat < 32)]
  rfl

theorem verifyFors_bound (s : Buf) (column : UInt32) : forsIndex s column < 1024 := by
  rw [UInt32.lt_iff_toNat_lt, forsIndex, low_bits _ 10 1023 rfl]
  exact Nat.mod_lt _ (by decide)

end Spec.Fast
