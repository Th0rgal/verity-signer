import Spec.Fast.VerifySeal
import LeanKey.Fast.CheckedProvision

namespace Spec.Fast.Journal

open LeanKey.Fast

def releasePrepared (prepared : Buf) : Buf :=
  verifySealF prepared

theorem releasePrepared_exact (prepared : Buf) :
    releasePrepared prepared = checkedRelease (bytesAt prepared 432 18 ++ bytesAt prepared 482 18)
      (bytesAt prepared 500 36) (bytesAt prepared 23000 5646) prepared := by
  have same := checkDigestReply_exact (bytesAt prepared 23000 5646) prepared
  rw [checkDigestReply, ite_eq_left rfl] at same
  rw [releasePrepared, verifySeal_exact, same, checkedRelease]

def releaseFixed (request candidate : Buf) (scratch : PublicBuf) (length pressed : UInt32)
    (before after : Slots) : Buf :=
  if enters request length pressed before after then
    releasePrepared (prepareFixed candidate (capturePublic request scratch))
  else refuseDemo candidate

theorem releaseFixed_iff (request candidate : Buf) (scratch : PublicBuf) (length pressed : UInt32)
    (before after : Slots) (wire : LeanKey.Bytes) :
    signedBytes (releaseFixed request candidate scratch length pressed before after) = some wire ↔
      checkFixedReply request candidate scratch length pressed before after wire = true := by
  unfold releaseFixed checkFixedReply
  split
  · dsimp only
    rw [releasePrepared_exact, checkedRelease_exact, checkReply_iff]
    generalize prepareFixed candidate (capturePublic request scratch) = prepared
    by_cases clean : at_ prepared 646 = 0
    · simp only [signedBytes, clean, ite_true, Option.some.injEq, true_and]
      by_cases same : bytesAt prepared 23000 5646 = wire
      · subst wire; split <;> simp_all
      · split <;> simp [same]
    · simp [signedBytes, clean]
  · simp [signedBytes, refuse_at candidate 646 (by decide)]

theorem releaseFixed_cleanup (request candidate : Buf) (scratch : PublicBuf) (length pressed : UInt32)
    (before after : Slots) (pos : Nat) (inside : pos < arena) (outside : pos < 23000 ∨ 28646 ≤ pos)
    (notFlag : pos ≠ 646) :
    at_ (releaseFixed request candidate scratch length pressed before after) pos = 0 := by
  unfold releaseFixed
  split
  · rw [releasePrepared_exact]
    exact checkedRelease_cleanup _ _ _ _ _ inside outside notFlag
  · simp [refuse_at candidate pos inside, notFlag]

theorem releaseFixed_refusal (request candidate : Buf) (scratch : PublicBuf) (length pressed : UInt32)
    (before after : Slots)
    (denied : signedBytes (releaseFixed request candidate scratch length pressed before after) = none) :
    let output := releaseFixed request candidate scratch length pressed before after
    replySize output = 0 ∧ ∀ pos, pos < arena → at_ output pos = if pos = 646 then 1 else 0 := by
  unfold releaseFixed at denied ⊢
  split at denied
  · rename_i admitted
    rw [ite_eq_left admitted]
    rw [releasePrepared_exact] at denied ⊢
    generalize prepareFixed candidate (capturePublic request scratch) = prepared at denied ⊢
    rw [checkedRelease_exact] at denied
    split at denied
    · contradiction
    · rename_i failed
      apply checkedRelease_refusal
      by_cases same : signedBytes prepared = some (bytesAt prepared 23000 5646)
      · exact .inr (Bool.eq_false_iff.mpr (fun valid => failed ⟨same, valid⟩))
      · exact .inl same
  · rename_i rejected
    rw [ite_eq_right rejected]
    exact ⟨refuse_silent candidate, refuse_at candidate⟩

def finishFixed (request : Buf) (scratch : PublicBuf) (length pressed : UInt32) (before after : Slots) : Buf :=
  if enters request length pressed before after then
    releaseFixed request (signProvisionedF request) scratch length pressed before after
  else refuseDemo request

theorem finishFixed_exact (request : Buf) (scratch : PublicBuf) (length pressed : UInt32)
    (before after : Slots) (seed : LeanKey.Bytes) (layout : KeyLayout request (LeanKey.keygen seed 10).2) :
    signedBytes (finishFixed request scratch length pressed before after) =
      if enters request length pressed before after then
        LeanKey.sign (LeanKey.keygen seed 10).2 (bytesAt request 500 36) else none := by
  unfold finishFixed
  split
  · rename_i admitted
    have same (wire : LeanKey.Bytes) := (releaseFixed_iff request (signProvisionedF request) scratch length pressed
      before after wire).trans (checkFixedProvisioned_iff request scratch length pressed before after wire seed layout)
    simp only [admitted, true_and] at same
    cases result : LeanKey.sign (LeanKey.keygen seed 10).2 (bytesAt request 500 36) with
    | some wire => exact (same wire).mpr result
    | none =>
      cases output : signedBytes (releaseFixed request (signProvisionedF request) scratch length pressed before after) with
      | none => rfl
      | some wire => exact ((same wire).mp output).symm.trans result
  · simp [signedBytes, refuse_at request 646 (by decide)]

theorem completeChecked_refines (request : Buf) (scratch : PublicBuf) (length pressed : UInt32)
    (before after : Slots) :
    completeCheckedF request scratch length pressed before.1 before.2 after.1 after.2 =
      finishFixed request scratch length pressed before after := by
  unfold finishFixed releaseFixed
  split
  · rename_i yes
    unfold enters at yes
    exact ite_eq_left (of_decide_eq_true yes)
  · rename_i no
    unfold enters at no
    exact ite_eq_right (fun test => no (decide_eq_true test))

theorem completeChecked_exact (request : Buf) (scratch : PublicBuf) (length pressed : UInt32)
    (before after : Slots) (seed : LeanKey.Bytes) (layout : KeyLayout request (LeanKey.keygen seed 10).2) :
    signedBytes (completeCheckedF request scratch length pressed before.1 before.2 after.1 after.2) =
      if enters request length pressed before after then
        LeanKey.sign (LeanKey.keygen seed 10).2 (bytesAt request 500 36) else none := by
  rw [completeChecked_refines, finishFixed_exact request scratch length pressed before after seed layout]

end Spec.Fast.Journal
