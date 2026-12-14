import Spec.Fast.Reply

namespace Tests.MutantsReply

open LeanKey.Fast Spec.Fast

def VerificationRequired (check : LeanKey.Bytes → LeanKey.Bytes → LeanKey.Bytes → Buf → Bool) : Prop :=
  ∀ pk message wire buffer, check pk message wire buffer = true → LeanKey.verify pk message wire = true

def CleanupRequired (finish : Buf → Buf) : Prop :=
  ∀ buffer, at_ buffer 646 = 0 → ∀ pos, pos < arena → (pos < 23000 ∨ 28646 ≤ pos) →
    at_ (finish buffer) pos = 0

def skipVerify (_pk _message wire : LeanKey.Bytes) (buffer : Buf) : Bool :=
  decide (replySize buffer = 5646 ∧ wire = bytesAt buffer 23000 5646)

def skipCleanup (buffer : Buf) : Buf := buffer

theorem verification_required : VerificationRequired checkReply := by
  intro pk message wire buffer accepted
  exact ((checkReply_iff ..).mp accepted).2

theorem cleanup_required : CleanupRequired sealReply := by
  intro buffer _ pos inside outside
  rw [sealReply_at _ _ inside, ite_eq_right (by omega)]

theorem reject_skipVerify : ¬ VerificationRequired skipVerify := by
  intro safe
  let scratch : Buf := ⟨⟨Array.replicate arena 0xa5⟩, by simp [ByteArray.size]⟩
  let buffer := store scratch 646 0
  have clean : at_ buffer 646 = 0 := by rw [store_at _ _ _ (by decide)]; rfl
  have verified := safe [] demoMessage (bytesAt buffer 23000 5646) buffer (by
    simp [skipVerify, replySize, flag_read, clean])
  rw [LeanKey.verify, ite_eq_left (Or.inl (by decide))] at verified
  exact Bool.false_ne_true verified

theorem reject_skipCleanup : ¬ CleanupRequired skipCleanup := by
  intro safe
  let scratch : Buf := ⟨⟨Array.replicate arena 0⟩, by simp [ByteArray.size]⟩
  let marked := store scratch 400 0xa5
  have clean : at_ (store marked 646 0) 646 = 0 := by rw [store_at _ _ _ (by decide)]; rfl
  have erased := safe _ clean 400 (by decide) (.inl (by decide))
  rw [skipCleanup, store_at _ _ _ (by decide), ite_eq_right (by decide),
    store_at _ _ _ (by decide), ite_eq_left (by decide)] at erased
  exact (by decide : (0xa5 : UInt8) ≠ 0) erased

end Tests.MutantsReply
