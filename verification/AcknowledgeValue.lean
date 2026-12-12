import LeanKey.Fast.Journal
import Init.Data.UInt.Bitwise
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace LeanKey.AcknowledgeValue

/-- Unsigned RV32 set-less-than, producing a word-valued flag. -/
def sltu (a b : UInt32) : UInt32 := if a < b then 1 else 0

/-- Value expressions in `layout.elf` at 0x60074058 through 0x6007408e.
The two branches preserve the instruction operand order, including `snez`
(as `sltu 0`) and addition of `0xffffffff` used to form the readback mask.

Spec card: `masks_eq` proves value refinement for all five UInt32 inputs,
including overflow. Instruction decoding, execution, memory, and hardware
are outside this value-level claim. A reachable positive case is
`masks 10 0 0 1 0 = 1`.
-/
def masks (limit left right readLeft readRight : UInt32) : UInt32 :=
  let charged := if right < left then 0 + left else 0 + right
  let ticket := (0 - sltu charged limit) &&& (charged + 1)
  if right < left then
    let mismatch := (left ^^^ readLeft) ||| (readRight ^^^ ticket)
    ticket &&& (sltu 0 mismatch + 0xffffffff)
  else
    let mismatch := (right ^^^ readRight) ||| (readLeft ^^^ ticket)
    ticket &&& (sltu 0 mismatch + 0xffffffff)

private theorem ones_and (a : UInt32) : (0xffffffff : UInt32) &&& a = a := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have bits : ∀ j : Fin 32, (0xffffffff : BitVec 32).getLsbD j.val = true := by decide
  change ((0xffffffff : BitVec 32) &&& a.toBitVec).getLsbD i = a.toBitVec.getLsbD i
  rw [BitVec.getLsbD_and, bits ⟨i, hi⟩, Bool.true_and]

private theorem and_ones (a : UInt32) : a &&& (0xffffffff : UInt32) = a := by
  rw [UInt32.and_comm, ones_and]

private theorem ticket_mask (charged limit : UInt32) :
    (0 - sltu charged limit) &&& (charged + 1) =
      (if charged < limit then charged + 1 else 0) := by
  unfold sltu
  split <;> simp only [UInt32.sub_self, UInt32.zero_and, show (0 - 1 : UInt32) = 0xffffffff from rfl, ones_and]

private theorem readback_mask (ticket a b c d : UInt32) :
    ticket &&& (sltu 0 ((a ^^^ b) ||| (c ^^^ d)) + 0xffffffff) =
      (if a = b ∧ c = d then ticket else 0) := by
  have hz : ((a ^^^ b) ||| (c ^^^ d)) = 0 ↔ a = b ∧ c = d := by
    rw [UInt32.or_eq_zero_iff, UInt32.xor_eq_zero_iff, UInt32.xor_eq_zero_iff]
  by_cases h : a = b ∧ c = d
  · have he := hz.mpr h
    rw [ite_eq_left h]
    simp only [sltu, he, UInt32.lt_irrefl, ite_false, UInt32.zero_add, and_ones]
  · have he : ¬ ((a ^^^ b) ||| (c ^^^ d)) = 0 := fun e => h (hz.mp e)
    have hp := UInt32.pos_iff_ne_zero.mpr he
    simp only [sltu, hp, ite_true, show (1 + 0xffffffff : UInt32) = 0 from rfl,
      UInt32.and_zero, h, ite_false]

theorem masks_eq (limit left right readLeft readRight : UInt32) :
    masks limit left right readLeft readRight =
      LeanKey.Fast.Journal.acknowledge limit left right readLeft readRight := by
  unfold masks
  simp only [UInt32.zero_add, ticket_mask]
  unfold LeanKey.Fast.Journal.acknowledge LeanKey.Fast.Journal.propose
    LeanKey.Fast.Journal.recover LeanKey.Fast.Journal.target
  by_cases h : right < left
  · have hn : ¬ left < right := by
      simp only [UInt32.lt_iff_toNat_lt] at *
      omega
    have hl : ¬ left ≤ right := by
      simp only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at *
      omega
    simp [h, hn, hl, readback_mask, Eq.comm]
  · have hl : left ≤ right := by
      simp only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at *
      omega
    have hm : (if left < right then right else left) = right := by
      split
      · rfl
      · simp only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le] at *
        exact UInt32.toNat_inj.mp (by omega)
    simp [h, hl, hm, readback_mask, Eq.comm, And.comm]

-- Positive traces exercise each path; the final case exercises increment wraparound.
example : masks 10 0 0 1 0 = 1 := by decide
example : masks 10 1 0 1 2 = 2 := by decide
example : masks 0xffffffff 0xffffffff 0 0xffffffff 0 = 0 := by decide

/-- Mutant: combine readback differences with AND instead of OR.
A matching peer then hides a mismatching ticket (and conversely).
-/
def mutantAnd (limit left right readLeft readRight : UInt32) : UInt32 :=
  let charged := if right < left then 0 + left else 0 + right
  let ticket := (0 - sltu charged limit) &&& (charged + 1)
  if right < left then
    let mismatch := (left ^^^ readLeft) &&& (readRight ^^^ ticket)
    ticket &&& (sltu 0 mismatch + 0xffffffff)
  else
    let mismatch := (right ^^^ readRight) &&& (readLeft ^^^ ticket)
    ticket &&& (sltu 0 mismatch + 0xffffffff)

theorem mutant_rejected :
    mutantAnd 10 0 0 0 0 = 1 ∧
    LeanKey.Fast.Journal.acknowledge 10 0 0 0 0 = 0 ∧
    mutantAnd 10 1 0 1 0 = 2 ∧
    LeanKey.Fast.Journal.acknowledge 10 1 0 1 0 = 0 := by decide

theorem mutant_not_refines :
    ¬ (∀ limit left right readLeft readRight : UInt32,
      mutantAnd limit left right readLeft readRight =
        LeanKey.Fast.Journal.acknowledge limit left right readLeft readRight) := by
  intro h
  have bad := h 10 0 0 0 0
  have mismatch : mutantAnd 10 0 0 0 0 ≠
      LeanKey.Fast.Journal.acknowledge 10 0 0 0 0 := by decide
  exact mismatch bad

end LeanKey.AcknowledgeValue

#print axioms LeanKey.AcknowledgeValue.masks_eq
#print axioms LeanKey.AcknowledgeValue.mutant_rejected
#print axioms LeanKey.AcknowledgeValue.mutant_not_refines
