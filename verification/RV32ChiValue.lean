import verification.RV32ThetaParity
import verification.RV32RoundsColumnValue

set_option autoImplicit false

namespace LeanKey.Machine.ChiValue

open LeanNative LeanKey.Fast LaneXor

private theorem pairBit (lo hi : UInt32) (i : Nat) (bound : i < 64) :
    (pair lo hi).toBitVec.getLsbD i =
      if i < 32 then lo.toBitVec.getLsbD i else hi.toBitVec.getLsbD (i - 32) := by
  simp only [pair, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft', BitVec.getLsbD_setWidth,
    show ((32 : UInt64).toBitVec % 64).toNat = 32 from rfl]
  have fits : i - 32 < 64 := by omega
  by_cases low : i < 32
  · simp only [low, bound, decide_true, Bool.not_true, Bool.true_and, Bool.false_and,
      Bool.or_false, ite_true]
  · simp only [low, bound, fits, decide_true, decide_false, Bool.not_false, Bool.true_and,
      BitVec.getLsbD_of_ge lo.toBitVec i (Nat.le_of_not_gt low), Bool.false_or, ite_false]

theorem chi (lo0 hi0 lo1 hi1 lo2 hi2 : UInt32) :
    pair (lo0 ^^^ ((lo1 ^^^ 0xffffffff) &&& lo2)) (hi0 ^^^ ((hi1 ^^^ 0xffffffff) &&& hi2)) =
      pair lo0 hi0 ^^^ ((~~~ pair lo1 hi1) &&& pair lo2 hi2) := by
  change _ = pair lo0 hi0 ^^^ ((pair 0xffffffff 0xffffffff ^^^ pair lo1 hi1) &&& pair lo2 hi2)
  rw [pair_xor, ← pair_xor 0xffffffff 0xffffffff, UInt32.xor_comm lo1, UInt32.xor_comm hi1]
  congr 1
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, pairBit _ _ i bound]
  split <;> simp only [UInt32.toBitVec_and, BitVec.getLsbD_and]

theorem load {data : RV32Memory.Bytes} {buf : Buf} (rep : Frame.Represents data buf)
    (lane : UInt32) (active : lane < 50) :
    pair (ThetaValue.limb (ThetaParity.bytes data) (8 * lane))
      (ThetaValue.limb (ThetaParity.bytes data) (8 * lane + 4)) = ld buf lane active := by
  rw [ThetaParity.limb_load, ThetaParity.limb_load]
  exact RoundsColumnValue.load50 rep lane active

end LeanKey.Machine.ChiValue

#print axioms LeanKey.Machine.ChiValue.chi
#print axioms LeanKey.Machine.ChiValue.load
