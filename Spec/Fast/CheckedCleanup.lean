import Spec.Fast.FixedRelease

namespace Spec.Fast.Journal

open LeanKey.Fast

variable (request : Buf) (scratch : PublicBuf) (length pressed : UInt32) (before after : Slots)

theorem completeChecked_cleanup (pos : Nat) (inside : pos < arena)
    (outside : pos < 23000 ∨ 28646 ≤ pos) (notFlag : pos ≠ 646) :
    at_ (completeCheckedF request scratch length pressed before.1 before.2 after.1 after.2) pos = 0 := by
  rw [completeChecked_refines, finishFixed]
  split
  · exact releaseFixed_cleanup _ _ _ _ _ _ _ pos inside outside notFlag
  · simp [refuse_at request pos inside, notFlag]

theorem completeChecked_success (wire : LeanKey.Bytes)
    (sent : signedBytes (completeCheckedF request scratch length pressed before.1 before.2 after.1 after.2) =
      some wire) :
    let output := completeCheckedF request scratch length pressed before.1 before.2 after.1 after.2
    at_ output 646 = 0 ∧ replySize output = 5646 ∧ wire.length = 5646 ∧
      ∀ pos, pos < arena → at_ output pos =
        if 23000 ≤ pos ∧ pos < 28646 then wire[pos - 23000]?.getD 0 else 0 := by
  have clean := completeChecked_cleanup request scratch length pressed before after
  generalize completeCheckedF request scratch length pressed before.1 before.2 after.1 after.2 = output at sent clean ⊢
  unfold signedBytes at sent
  split at sent
  · rename_i flag
    cases Option.some.inj sent
    refine ⟨flag, by simp [replySize, flag_read, flag], by simp [bytesAt], ?_⟩
    intro pos inside
    split
    · rename_i bounds
      have index : pos - 23000 < 5646 := Nat.sub_lt_left_of_lt_add bounds.1 bounds.2
      simp [bytesAt, index, Nat.add_sub_of_le bounds.1]
    · rename_i outside
      by_cases status : pos = 646
      · exact status ▸ flag
      · apply clean pos inside _ status
        exact (Nat.lt_or_ge pos 23000).imp_right fun lower =>
          Nat.le_of_not_lt fun upper => outside ⟨lower, upper⟩
  · contradiction

theorem completeChecked_refusal
    (silent : signedBytes (completeCheckedF request scratch length pressed before.1 before.2 after.1 after.2) = none) :
    let output := completeCheckedF request scratch length pressed before.1 before.2 after.1 after.2
    at_ output 646 = 1 ∧ replySize output = 0 ∧
      ∀ pos, pos < arena → at_ output pos = if pos = 646 then 1 else 0 := by
  rw [completeChecked_refines, finishFixed] at silent ⊢
  split at silent
  · rename_i admitted
    rw [ite_eq_left admitted]
    obtain ⟨size, wiped⟩ := releaseFixed_refusal request (signProvisionedF request) scratch length pressed
      before after silent
    exact ⟨by simpa using wiped 646 (by decide), size, wiped⟩
  · rename_i denied
    rw [ite_eq_right denied]
    exact ⟨by simpa using refuse_at request 646 (by decide), refuse_silent request, refuse_at request⟩

theorem completeChecked_denied (denied : enters request length pressed before after = false) :
    let output := completeCheckedF request scratch length pressed before.1 before.2 after.1 after.2
    signedBytes output = none ∧ at_ output 646 = 1 ∧ replySize output = 0 ∧
      ∀ pos, pos < arena → at_ output pos = if pos = 646 then 1 else 0 := by
  have silent : signedBytes (completeCheckedF request scratch length pressed before.1 before.2 after.1 after.2) = none := by
    rw [completeChecked_refines, finishFixed]
    simp [denied, signedBytes, refuse_at request 646 (by decide)]
  exact ⟨silent, completeChecked_refusal request scratch length pressed before after silent⟩

end Spec.Fast.Journal
