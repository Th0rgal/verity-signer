import LeanKey.Fast.Verify
import Spec.Fast.Reply

namespace Spec.Fast

open LeanKey.Fast

def verificationInput (pos : Nat) : Prop :=
  (432 ≤ pos ∧ pos < 450) ∨ (482 ≤ pos ∧ pos < 536) ∨ (23000 ≤ pos ∧ pos < 28646)

instance (pos : Nat) : Decidable (verificationInput pos) := by
  unfold verificationInput
  infer_instance

theorem prepareVerify_at (s : Buf) (pos : Nat) (inside : pos < arena) :
    at_ (prepareVerify s) pos =
      if at_ s 646 = 0 then (if verificationInput pos then at_ s pos else 0)
      else if pos = 646 then 1 else 0 := by
  rw [prepareVerify, flag_read]
  by_cases clean : at_ s 646 = 0
  · rw [ite_eq_right (fun bad => bad clean), ite_eq_left clean]
    simp only [wipeLoop_at _ 28646 65536 (by decide), wipeLoop_at _ 536 23000 (by decide),
      wipeLoop_at _ 450 482 (by decide), wipeLoop_at _ 0 432 (by decide), UInt32.reduceToNat]
    unfold arena at inside
    by_cases keep : verificationInput pos
    · rw [ite_eq_left keep]
      unfold verificationInput at keep
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right keep]
      unfold verificationInput at keep
      by_cases last : 28646 ≤ pos
      · rw [ite_eq_left ⟨last, inside⟩]
      rw [ite_eq_right (by omega)]
      by_cases middle : 536 ≤ pos
      · have below := Nat.lt_of_not_ge last
        rw [ite_eq_left ⟨middle, Nat.lt_of_not_ge (fun ge => keep (.inr (.inr ⟨ge, below⟩)))⟩]
      rw [ite_eq_right (by omega)]
      by_cases secret : 450 ≤ pos
      · have below := Nat.lt_of_not_ge middle
        rw [ite_eq_left ⟨secret, Nat.lt_of_not_ge (fun ge => keep (.inr (.inl ⟨ge, below⟩)))⟩]
      have below := Nat.lt_of_not_ge secret
      rw [ite_eq_right (by omega), ite_eq_left ⟨Nat.zero_le _, Nat.lt_of_not_ge (fun ge => keep (.inl ⟨ge, below⟩))⟩]
  · rw [ite_eq_left clean, ite_eq_right clean, refuse_at _ _ inside]

theorem prepareVerify_region (s : Buf) (clean : at_ s 646 = 0) (offset count : Nat)
    (withinInput : ∀ pos, offset ≤ pos → pos < offset + count → verificationInput pos) :
    bytesAt (prepareVerify s) offset count = bytesAt s offset count := by
  apply bytesAt_congr
  intro pos low high
  have keep := withinInput pos low high
  have inside : pos < arena := by unfold arena; unfold verificationInput at keep; omega
  rw [prepareVerify_at s pos inside, ite_eq_left clean, ite_eq_left keep]

theorem prepareVerify_signed (s : Buf) : signedBytes (prepareVerify s) = signedBytes s := by
  simp only [signedBytes, prepareVerify_at s 646 (by decide)]
  by_cases clean : at_ s 646 = 0
  · rw [prepareVerify_region s clean 23000 5646 (fun _ lo hi => .inr (.inr ⟨lo, hi⟩))]
    simp [clean, verificationInput]
  · simp [clean]

theorem prepareVerify_check (pk message wire : LeanKey.Bytes) (s : Buf) :
    checkReply pk message wire (prepareVerify s) = checkReply pk message wire s := by
  apply Bool.eq_iff_iff.mpr
  rw [checkReply_iff, checkReply_iff, prepareVerify_signed]

theorem prepareVerify_inputs (s : Buf) (clean : at_ s 646 = 0) :
    bytesAt (prepareVerify s) 432 18 ++ bytesAt (prepareVerify s) 482 18 =
      bytesAt s 432 18 ++ bytesAt s 482 18 ∧
    bytesAt (prepareVerify s) 500 36 = bytesAt s 500 36 := by
  rw [prepareVerify_region s clean 432 18 (fun _ lo hi => .inl ⟨lo, hi⟩),
    prepareVerify_region s clean 482 18 (fun _ lo hi => .inr (.inl ⟨lo, by omega⟩)),
    prepareVerify_region s clean 500 36 (fun _ lo hi => .inr (.inl ⟨by omega, hi⟩))]
  exact ⟨rfl, rfl⟩

namespace Journal

theorem prepareVerify_release (request candidate : Buf) (length pressed : UInt32) (before after : Slots) :
    signedBytes (releaseCandidate request (prepareVerify candidate) length pressed before after) =
      signedBytes (releaseCandidate request candidate length pressed before after) := by
  have same (wire : LeanKey.Bytes) :
      signedBytes (releaseCandidate request (prepareVerify candidate) length pressed before after) = some wire ↔
      signedBytes (releaseCandidate request candidate length pressed before after) = some wire := by
    rw [releaseCandidate_iff, releaseCandidate_iff, prepareVerify_signed]
  cases left : signedBytes (releaseCandidate request (prepareVerify candidate) length pressed before after) with
  | some wire => exact ((same wire).mp left).symm
  | none =>
    cases right : signedBytes (releaseCandidate request candidate length pressed before after) with
    | none => rfl
    | some wire => exact left.symm.trans ((same wire).mpr right)

end Journal
end Spec.Fast
