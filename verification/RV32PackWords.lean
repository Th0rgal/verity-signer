import verification.RV32LanePack

namespace LeanKey.Machine.PackWords

theorem join (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    let lo := ((b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)) |||
      (b0.toUInt32 ||| (b1.toUInt32 <<< 8))
    let hi := (b6.toUInt32 <<< 16) ||| (b4.toUInt32 ||| (b5.toUInt32 <<< 8))
    lo.toUInt64 ||| ((hi ||| (b7.toUInt32 <<< 24)).toUInt64 <<< 32) =
      LanePack.pack b0.toUInt32 b1.toUInt32 b2.toUInt32 b3.toUInt32
        b4.toUInt32 b5.toUInt32 b6.toUInt32 b7.toUInt32 := by
  dsimp only [LanePack.pack]
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, UInt32.toBitVec_or, UInt64.toBitVec_shiftLeft,
    UInt32.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt8.toBitVec_toUInt32,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft']
  simp only [show ((8 : UInt32).toBitVec % 32).toNat = 8 by rfl,
    show ((16 : UInt32).toBitVec % 32).toNat = 16 by rfl,
    show ((24 : UInt32).toBitVec % 32).toNat = 24 by rfl,
    show ((8 : UInt64).toBitVec % 64).toNat = 8 by rfl,
    show ((16 : UInt64).toBitVec % 64).toNat = 16 by rfl,
    show ((24 : UInt64).toBitVec % 64).toNat = 24 by rfl,
    show ((32 : UInt64).toBitVec % 64).toNat = 32 by rfl,
    show ((40 : UInt64).toBitVec % 64).toNat = 40 by rfl,
    show ((48 : UInt64).toBitVec % 64).toNat = 48 by rfl,
    show ((56 : UInt64).toBitVec % 64).toNat = 56 by rfl, Nat.sub_sub,
    Nat.reduceAdd]
  iterate 64
    cases i
    · simp (config := { ground := true }) (disch := decide) [BitVec.getLsbD_of_ge]
    rename_i i
  exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 64 i) hi)

end LeanKey.Machine.PackWords

#print axioms LeanKey.Machine.PackWords.join
