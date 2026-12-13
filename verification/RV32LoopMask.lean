import verification.RV32Padding

set_option autoImplicit false

namespace LeanKey.Machine.LoopMask

open LeanNative.RV32Leaf LeanKey.Fast

def mask (relative delta tag : UInt32) :=
  (Op.sltu.eval 0 (relative + delta) + 0xffffffff) &&& tag

theorem relative (lane size offset : UInt32) :
    8 * (lane - 1) - size + (8 + offset) = 8 * lane + offset - size := by
  rw [UInt32.mul_sub, UInt32.mul_one, UInt32.sub_eq_add_neg _ size,
    UInt32.add_assoc, UInt32.add_comm (-size), ← UInt32.add_assoc,
    ← UInt32.add_assoc, UInt32.sub_add_cancel, UInt32.add_neg_eq_sub]

theorem matches_domain (lane size offset tag : UInt32) :
    mask (8 * (lane - 1) - size) (8 + offset) tag = Padding.domain (8 * lane + offset) size tag := by
  simp only [mask, relative, Padding.domain, Op.eval, UInt32.pos_iff_ne_zero,
    Ne, UInt32.sub_eq_iff_eq_add, UInt32.zero_add, UInt32.xor_eq_zero_iff]

theorem last_bit (lane : UInt32) :
    (Op.sltu.eval (0 ^^^ (120 - 8 * (lane - 1))) 1 <<< 7) = Padding.terminal (8 * lane + 7) := by
  have hit : 120 - 8 * (lane - 1) = 0 ↔ 8 * lane + 7 = 135 := by
    rw [UInt32.sub_eq_iff_eq_add, UInt32.zero_add, UInt32.mul_sub, UInt32.mul_one,
      eq_comm, UInt32.sub_eq_iff_eq_add]
    exact eq_comm.trans ((UInt32.sub_eq_iff_eq_add (a := 135) (b := 7) (c := 8 * lane)).trans eq_comm)
  rw [Padding.terminal_eq]
  simp only [Op.eval, UInt32.zero_xor, UInt32.lt_one_iff, hit]
  split <;> rfl

theorem interior (input : Buf) (region : Region) (tag : UInt8) (lane offset : UInt32)
    (early : offset < 7) :
    (rdz input region (8 * lane + offset)).toUInt32 ^^^
      mask (8 * (lane - 1) - region.len) (8 + offset) tag.toUInt32 =
        (inB input region tag true 0 (8 * lane + offset)).toUInt32 := by
  rw [matches_domain]
  simpa only [UInt32.zero_add] using Padding.interior input region tag 0 lane offset early

theorem final (input : Buf) (region : Region) (tag : UInt8) (lane : UInt32) :
    (rdz input region (8 * lane + 7)).toUInt32 ^^^
      (Op.sltu.eval (0 ^^^ (120 - 8 * (lane - 1))) 1 <<< 7) ^^^
      mask (8 * (lane - 1) - region.len) 15 tag.toUInt32 =
        (inB input region tag true 0 (8 * lane + 7)).toUInt32 := by
  rw [last_bit, show (15 : UInt32) = 8 + 7 from rfl, matches_domain]
  simpa only [UInt32.zero_add] using Padding.final_byte input region tag 0 (8 * lane + 7)

theorem missing_carry : mask (64 - 72) 8 31 = 31 ∧ mask (64 - 72) 7 31 = 0 := by decide

end LeanKey.Machine.LoopMask

#print axioms LeanKey.Machine.LoopMask.relative
#print axioms LeanKey.Machine.LoopMask.matches_domain
#print axioms LeanKey.Machine.LoopMask.last_bit
#print axioms LeanKey.Machine.LoopMask.interior
#print axioms LeanKey.Machine.LoopMask.final
#print axioms LeanKey.Machine.LoopMask.missing_carry
