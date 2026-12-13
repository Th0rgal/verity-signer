import LeanNative.Semantics.RV32Memory

set_option autoImplicit false

namespace LeanKey.Machine.PackedWord

def word (a b c d : UInt8) : UInt32 :=
  ⟨d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec⟩

theorem low (a b c d : UInt8) :
    word a b c d = ((c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)) |||
      (a.toUInt32 ||| (b.toUInt32 <<< 8)) := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [word, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  iterate 32
    cases i
    · simp (config := { ground := true }) (disch := decide) [BitVec.getLsbD_of_ge]
    rename_i i
  exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 32 i) hi)

end LeanKey.Machine.PackedWord

#print axioms LeanKey.Machine.PackedWord.low
