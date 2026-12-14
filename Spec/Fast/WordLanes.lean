import LeanKey.Fast.WordLanes
import Spec.Fast.Loops

set_option autoImplicit false

namespace Spec.Fast.WordLanes

open LeanKey.Fast LeanKey.Fast.WordLanes

def half (upper : Bool) (value : UInt64) : UInt32 :=
  (value >>> (if upper then 32 else 0)).toUInt32

theorem chiHalf (upper : Bool) (current next last : UInt64) :
    half upper (current ^^^ (~~~next &&& last)) =
      chiWord (half upper current) (half upper next) (half upper last) := by
  change half upper (current ^^^ ((0xffffffffffffffff ^^^ next) &&& last)) = _
  simp only [half, chiWord, UInt64.shiftRight_xor, UInt64.shiftRight_and,
    UInt64.toUInt32_xor, UInt64.toUInt32_and]
  rw [UInt32.xor_comm _ 0xffffffff]
  cases upper <;> rfl

theorem chiLane (buffer : Buf) (lane : UInt32) (bound : lane < 25) (upper : Bool) :
    half upper (ld (chiF buffer 0) lane (by idx)) =
      chiWord (half upper (ld buffer (25 + lane) (by idx)))
        (half upper (ld buffer (25 + 5 * (lane / 5) + (lane + 1) % 5) (nb1_lt lane bound)))
        (half upper (ld buffer (25 + 5 * (lane / 5) + (lane + 2) % 5) (nb2_lt lane bound))) := by
  rw [(chiF_spec buffer 0).2 lane bound (by idx), chiHalf]

theorem parityLane (buffer : Buf) (column : UInt32) (bound : column < 5) (upper : Bool) :
    half upper (col buffer column bound) =
      parityWord (half upper (ld buffer column (by idx))) (half upper (ld buffer (column + 5) (by idx)))
        (half upper (ld buffer (column + 10) (by idx))) (half upper (ld buffer (column + 15) (by idx)))
        (half upper (ld buffer (column + 20) (by idx))) := by
  simp only [col, parityWord, half, UInt64.shiftRight_xor, UInt64.toUInt32_xor]

end Spec.Fast.WordLanes
