import verification.RV32LaneXor

set_option autoImplicit false

namespace LeanKey.Machine.StoreValue

open LaneXor

theorem split_bytes (low high : UInt32) :
    let byte := fun pos : UInt32 => (pair low high >>> (8 * pos.toUInt64)).toUInt8
    byte 0 = low.toUInt8 ∧ byte 1 = (low >>> 8).toUInt8 ∧ byte 2 = (low >>> 16).toUInt8 ∧
    byte 3 = (low >>> 24).toUInt8 ∧ byte 4 = high.toUInt8 ∧ byte 5 = (high >>> 8).toUInt8 ∧
    byte 6 = (high >>> 16).toUInt8 ∧ byte 7 = (high >>> 24).toUInt8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro index bound
    simp only [pair, UInt64.toBitVec_toUInt8, UInt32.toBitVec_toUInt8,
      UInt64.toBitVec_shiftRight, UInt32.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft,
      UInt64.toBitVec_or, UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
    iterate 8
      cases index
      · simp (config := { ground := true }) (disch := decide) [BitVec.getLsbD_of_ge]
      rename_i index
    exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 8 index) bound)

end LeanKey.Machine.StoreValue

#print axioms LeanKey.Machine.StoreValue.split_bytes
