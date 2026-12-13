import verification.RV32PiRotate
import verification.RV32LaneXor
import LeanKey.Fast.Permute

set_option autoImplicit false

namespace LeanKey.Machine.PiAllRotations

open LeanKey.Fast LaneXor PiRotate

private theorem pairBit (lo hi : UInt32) (i : Nat) (bound : i < 64) :
    (pair lo hi).toBitVec.getLsbD i =
      if i < 32 then lo.toBitVec.getLsbD i else hi.toBitVec.getLsbD (i - 32) := by
  simp only [pair, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft', BitVec.getLsbD_setWidth,
    show ((32 : UInt64).toBitVec % 64).toNat = 32 from rfl]
  split <;> simp (disch := omega) [*, BitVec.getLsbD_of_ge]
  omega

private theorem halfBit (lo hi amount : UInt32) (s i : Nat) (bound : i < 32)
    (left : ((amount &&& 31).toBitVec % 32).toNat = s)
    (right : 1 + (((amount ^^^ 0xffffffff) &&& 31).toBitVec % 32).toNat = 32 - s)
    (small : s < 32) :
    (half lo hi amount).toBitVec.getLsbD i =
      if i < s then hi.toBitVec.getLsbD (32 - s + i) else lo.toBitVec.getLsbD (i - s) := by
  simp only [half, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft', BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight,
    show ((1 : UInt32).toBitVec % 32).toNat = 1 from rfl, ← Nat.add_assoc, left, right]
  split <;> simp (disch := omega) [*, BitVec.getLsbD_of_ge]

private theorem rotBit (word amount : UInt64) (n i : Nat) (bound : i < 64)
    (nz : amount ≠ 0) (left : (amount.toBitVec % 64).toNat = n)
    (right : ((64 - amount).toBitVec % 64).toNat = 64 - n) (small : n < 64) :
    (rotF word amount).toBitVec.getLsbD i =
      word.toBitVec.getLsbD (if i < n then 64 - n + i else i - n) := by
  simp only [rotF, ite_eq_right nz, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft', BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight,
    left, right]
  split <;> simp (disch := omega) [*, BitVec.getLsbD_of_ge]

private theorem shifts : ∀ k : Fin 24,
    let a := rhoF (k.val + 1).toUInt32
    let n := a.toNat
    let s := n % 32
    a ≠ 0 ∧ n < 64 ∧ (a.toBitVec % 64).toNat = n ∧
      ((64 - a).toBitVec % 64).toNat = 64 - n ∧
      ((a.toUInt32 &&& 31).toBitVec % 32).toNat = s ∧
      1 + (((a.toUInt32 ^^^ 0xffffffff) &&& 31).toBitVec % 32).toNat = 32 - s ∧
      (((a.toUInt32 <<< 26) >>> 31) = 0 ↔ n < 32) := by decide +kernel

theorem rotate (k : Fin 24) (lo hi : UInt32) :
    let a := rhoF (k.val + 1).toUInt32
    let x13 := (a.toUInt32 <<< 26) >>> 31
    let low := if x13 = 0 then lo else hi
    let high := if x13 = 0 then hi else lo
    pair (half low high a.toUInt32) (half high low a.toUInt32) = rotF (pair lo hi) a := by
  let a := rhoF (k.val + 1).toUInt32
  let n := a.toNat
  let s := n % 32
  obtain ⟨nz, small, left, right, wordLeft, wordRight, swap⟩ := shifts k
  change a ≠ 0 at nz
  change n < 64 at small
  change ((a.toUInt32 <<< 26) >>> 31 = 0 ↔ n < 32) at swap
  dsimp only
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  rw [pairBit _ _ _ bound, rotBit _ a n i bound nz left right small]
  have source : (if i < n then 64 - n + i else i - n) < 64 := by split <;> omega
  rw [pairBit _ _ _ source]
  have bits := fun l h j (hj : j < 32) =>
    halfBit l h a.toUInt32 s j hj wordLeft wordRight (Nat.mod_lt _ (by decide))
  by_cases upper : i < 32 <;> first
    | rw [ite_eq_left upper, bits _ _ i upper]
    | rw [ite_eq_right upper, bits _ _ (i - 32) (by omega)]
  all_goals
    rw [show rhoF (k.val + 1).toUInt32 = a from rfl]
    simp only [swap]
    dsimp only [s]
    by_cases lower : n < 32 <;> by_cases wraps : i < n <;>
      simp only [lower, wraps, ite_true, ite_false] <;>
      (repeat' first | (exfalso; omega) | split) <;> congr 1 <;> omega

end LeanKey.Machine.PiAllRotations

#print axioms LeanKey.Machine.PiAllRotations.rotate
