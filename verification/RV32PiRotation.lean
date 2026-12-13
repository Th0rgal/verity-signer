import verification.RV32PiRotate
import verification.RV32PiReady

set_option autoImplicit false

namespace LeanKey.Machine.PiRotation

open LeanNative LeanKey.Fast LaneXor PiRotate

theorem carry (word : UInt32) : word >>> 1 >>> 30 = word >>> 31 := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro index _
  simp only [UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]
  change word.toBitVec.getLsbD (1 + (30 + index)) = word.toBitVec.getLsbD (31 + index)
  rw [← Nat.add_assoc]

theorem rotate (lo hi : UInt32) :
    pair (half lo hi 1) (half hi lo 1) = rotF (pair lo hi) (rhoF 1) := by
  change pair ((lo <<< 1) ||| (hi >>> 1 >>> 30)) ((hi <<< 1) ||| (lo >>> 1 >>> 30)) = _
  rw [carry, carry, UInt32.or_comm (hi <<< 1)]
  exact ThetaFinish.rot1 lo hi

theorem computed (regs : Frame.Regs) (data : RV32Memory.Bytes) (amount : regs 27 = (rhoF 1).toUInt32) :
    pair (PiRotate.result regs data 12) (PiRotate.result regs data 8) =
      rotF (pair (regs 10) (regs 11)) (rhoF 1) := by
  obtain ⟨_, _, _, _, _, _, lo, hi, _⟩ := output regs data
  rw [lo, hi, amount]
  exact rotate _ _

end LeanKey.Machine.PiRotation

#print axioms LeanKey.Machine.PiRotation.carry
#print axioms LeanKey.Machine.PiRotation.rotate
#print axioms LeanKey.Machine.PiRotation.computed
