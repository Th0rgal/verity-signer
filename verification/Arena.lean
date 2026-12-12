import Spec.Fast.Sign

set_option autoImplicit false

namespace LeanKey.Upstream

open LeanKey.Fast _root_.Spec.Fast _root_.Spec.Fast.Journal

def visibleByte (output : Option Bytes) (pos : Nat) : UInt8 :=
  match output with
  | none => if pos = 646 then 1 else 0
  | some signature => if 23000 ≤ pos ∧ pos < 28646 then signature.getD (pos - 23000) 0 else 0

private theorem rejected (input : Buf) (pos : Nat) (inside : pos < arena) :
    at_ (refuseDemo input) pos = visibleByte (signedBytes (refuseDemo input)) pos := by
  rw [signedBytes, refuse_at _ 646 (by decide), refuse_at _ _ inside]
  rfl

private theorem sealed (input : Buf) (pos : Nat) (inside : pos < arena) :
    at_ (sealReply input) pos = visibleByte (signedBytes (sealReply input)) pos := by
  have flag : at_ (sealReply input) 646 = 0 := by rw [sealReply_at _ _ (by decide)]; simp
  rw [signedBytes, ite_eq_left flag, visibleByte]
  split
  · rename_i bounds
    have index : pos - 23000 < 5646 := by omega
    rw [bytesAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using index),
      List.getElem_map, List.getElem_range, Nat.add_sub_of_le bounds.1]
    rfl
  · rename_i outside
    rw [sealReply_at _ _ inside, ite_eq_right (fun hit => outside hit.2)]

theorem arena_visible (input : Buf) (length pressed : UInt32) (before after : Slots)
    (pos : Nat) (inside : pos < arena) :
    let result := completeDemo input length pressed before.1 before.2 after.1 after.2
    at_ result pos = visibleByte (signedBytes result) pos := by
  rw [dispatch]
  split
  · dsimp only
    split
    · exact rejected _ _ inside
    · split
      · exact rejected _ _ inside
      · exact sealed _ _ inside
  · exact rejected _ _ inside

def Authorized (message : Bytes) (length pressed : UInt32) (before after : Slots) : Prop :=
  Valid before ∧ length.toNat = 36 ∧ pressed.toNat = 1 ∧ high before < 340000 ∧
    message = demoMessage ∧
    after = if before.1 ≤ before.2 then (before.2 + 1, before.2) else (before.1, before.1 + 1)

private theorem exact_match (condition : Prop) [Decidable condition] (ticket : UInt32)
    (nonzero : ticket ≠ 0) : (if condition then ticket else 0) = ticket ↔ condition := by
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false (Ne.symm nonzero) (by assumption)

open LeanKey.Fast.Journal in
theorem enters_iff (input : Buf) (length pressed : UInt32) (before after : Slots) :
    enters input length pressed before after = true ↔
      Authorized (bytesAt input 500 36) length pressed before after := by
  rw [enters, decide_eq_true_eq, Authorized, prepareDemo, ← coherent_iff]
  split
  · rename_i valid
    rw [exact_readback]
    have ticket := demo_ticket input length pressed (recover before.1 before.2)
    rw [recovery] at ticket
    split at ticket
    · rename_i allow
      have same : demoTicket input length pressed (recover before.1 before.2) =
          propose standardLimit before.1 before.2 := by
        apply UInt32.toNat_inj.mp
        rw [ticket, decision standardLimit before, ite_eq_left (show high before < standardLimit.toNat from allow.2.2.1)]
      have next : writeSlot before (propose standardLimit before.1 before.2) =
          if before.1 ≤ before.2 then (before.2 + 1, before.2) else (before.1, before.1 + 1) := by
        have room : recover before.1 before.2 < standardLimit := by
          rw [UInt32.lt_iff_toNat_lt, recovery]; exact allow.2.2.1
        rw [writeSlot, propose, ite_eq_left room, target, recover]
        simp only [UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt]
        by_cases order : before.1.toNat ≤ before.2.toNat
        · rw [ite_eq_left order, ite_eq_left order, ite_eq_left (rfl : (0 : UInt32) = 0)]
          split
          · rfl
          · have equal : before.1 = before.2 := UInt32.toNat_inj.mp (by omega)
            rw [equal]
        · rw [ite_eq_right order, ite_eq_right order,
            ite_eq_right (show ¬ before.1.toNat < before.2.toNat by omega)]
          rfl
      have nonzero : demoTicket input length pressed (recover before.1 before.2) ≠ 0 := by
        intro zero; rw [zero] at ticket; exact Nat.zero_ne_add_one _ ticket
      rw [next, ← same]
      simp only [valid, allow.1, allow.2.1, allow.2.2.1, allow.2.2.2, nonzero, true_and,
        ne_eq, not_false_eq_true]
      exact exact_match _ _ nonzero
    · rename_i denied
      have zero := UInt32.toNat_inj.mp (show (demoTicket input length pressed
        (recover before.1 before.2)).toNat = (0 : UInt32).toNat from ticket)
      rw [zero]; simp only [ne_eq, not_true_eq_false, false_and, false_iff]
      exact fun hit => denied ⟨hit.2.1, hit.2.2.1, hit.2.2.2.1, hit.2.2.2.2.1⟩
  · rename_i invalid; simp [invalid]

theorem final_ticket : Authorized demoMessage 36 1 (339998, 339999) (340000, 339999) := by
  unfold Authorized Valid high
  decide

theorem stale_readback : ¬ Authorized demoMessage 36 1 (339998, 339999) (339998, 339999) := by
  intro accepted
  exact (by decide : (339998, 339999) ≠ ((340000, 339999) : Slots)) accepted.2.2.2.2.2

theorem exhausted (message : Bytes) (length pressed : UInt32) (after : Slots) :
    ¬ Authorized message length pressed (340000, 339999) after := by
  intro accepted
  exact (by decide : ¬ high (340000, 339999) < 340000) accepted.2.2.2.1

theorem no_residue (input : Buf) (length pressed : UInt32) (before after : Slots)
    (pos : Nat) (low : 400 ≤ pos) (highBound : pos < 432) :
    at_ (completeDemo input length pressed before.1 before.2 after.1 after.2) pos = 0 := by
  rw [arena_visible input length pressed before after pos (by unfold arena; omega)]
  cases signedBytes _ with
  | none => exact ite_eq_right (by omega : pos ≠ 646)
  | some signature => exact ite_eq_right (by omega : ¬ (23000 ≤ pos ∧ pos < 28646))

end LeanKey.Upstream

#print axioms LeanKey.Upstream.arena_visible
#print axioms LeanKey.Upstream.enters_iff
#print axioms LeanKey.Upstream.final_ticket
#print axioms LeanKey.Upstream.stale_readback
#print axioms LeanKey.Upstream.exhausted
#print axioms LeanKey.Upstream.no_residue
