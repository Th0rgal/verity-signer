/-
  LeanKey.Fast.Idx: the `idx` tactic, which discharges `UInt32` index bounds in `Nat`. It is kept
  out of the code modules so that its syntax rules are not compiled into the firmware.
-/

namespace LeanKey.Fast

/-- Index side conditions over `UInt32`, discharged in `Nat`. -/
macro "idx" : tactic => `(tactic| (
  simp only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, UInt32.toNat_add, UInt32.toNat_mul,
    UInt32.toNat_div, UInt32.toNat_mod, UInt32.reduceToNat] at * <;>
  omega))

end LeanKey.Fast
