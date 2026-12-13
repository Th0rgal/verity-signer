import verification.RV32PiValue

set_option autoImplicit false

namespace LeanKey.Machine.PiTheta

open LeanNative LeanKey.Fast LaneXor

theorem computed {data : RV32Memory.Bytes} {buf : Buf} (rep : Frame.Represents data buf) :
    pair (PiValue.low (ThetaParity.bytes data)) (PiValue.high (ThetaParity.bytes data)) =
      theta buf 1 (by decide) := by
  have lane (i : UInt32) (bound : i < 25) :
      ld buf i (UInt32.lt_trans bound (by decide)) =
        pair (RV32Word.load data (Wipe.base + 8 * i))
          (RV32Word.load data (Wipe.base + (8 * i + 4))) :=
    (RoundsColumnValue.load rep i bound).symm
  unfold PiValue.low PiValue.high
  rw [pair_xor, pair_xor, ThetaFinish.rot1]
  change _ = ld buf 1 (by decide) ^^^ col buf 0 (by decide) ^^^ rotF (col buf 2 (by decide)) 1
  simp only [PiValue.column, ThetaValue.parity, pair_xor, ThetaParity.limb_load, col]
  simp only [lane 1 (by decide), lane 0 (by decide), lane (0 + 5) (by decide),
    lane (0 + 10) (by decide), lane (0 + 15) (by decide), lane (0 + 20) (by decide),
    lane 2 (by decide), lane (2 + 5) (by decide), lane (2 + 10) (by decide),
    lane (2 + 15) (by decide), lane (2 + 20) (by decide), UInt64.xor_assoc]
  rfl

end LeanKey.Machine.PiTheta

#print axioms LeanKey.Machine.PiTheta.computed
