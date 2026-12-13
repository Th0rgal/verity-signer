import LeanNative.Semantics.RV32Leaf

set_option autoImplicit false

namespace LeanKey.Machine.RhoIndex

open LeanNative.RV32Leaf

theorem quotient (value : UInt32) :
    (Op.mulhu.eval value 0xcccccccd >>> 2) = value / 5 := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, UInt32.toNat_div]
  unfold Op.eval
  rw [UInt32.toNat_ofNat']
  change value.toNat * 3435973837 / 4294967296 % 4294967296 / 4 = value.toNat / 5
  have limit : value.toNat < 4294967296 := value.toNat_lt
  rw [Nat.mod_eq_of_lt (by omega), Nat.div_div_eq_div_mul]
  omega

theorem wrong_multiplier : (Op.mulhu.eval 5 0xcccccccc >>> 2) ≠ (5 : UInt32) / 5 := by decide +kernel

theorem remainder (value : UInt32) :
    (8 : UInt32) * value + (Op.mulhu.eval value 0xcccccccd >>> 2) * 0xffffffd8 =
      (8 : UInt32) * (value % 5) := by
  rw [quotient]
  have factor : (0xffffffd8 : UInt32) = -(8 * 5) := rfl
  have split : value % 5 + 5 * (value / 5) = value := by
    have eq := congrArg UInt32.ofNat (Nat.mod_add_div value.toNat (5 : UInt32).toNat)
    rw [UInt32.ofNat_add, UInt32.ofNat_mul, UInt32.ofNat_toNat] at eq
    simpa only [← UInt32.toNat_mod, ← UInt32.toNat_div, UInt32.ofNat_toNat] using eq
  rw [factor, UInt32.mul_neg, ← UInt32.sub_eq_add_neg, UInt32.mul_comm (value / 5),
    UInt32.mul_assoc, ← UInt32.mul_sub, show value - 5 * (value / 5) = value % 5 by
      exact (congrArg (· - 5 * (value / 5)) split.symm).trans (UInt32.add_sub_cancel ..)]

end LeanKey.Machine.RhoIndex

#print axioms LeanKey.Machine.RhoIndex.quotient
#print axioms LeanKey.Machine.RhoIndex.wrong_multiplier
#print axioms LeanKey.Machine.RhoIndex.remainder
