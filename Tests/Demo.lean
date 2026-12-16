import Spec.Fast.Provision

namespace Spec.Fast.Tests

open LeanKey.Fast

def staleReply (s : Buf) (length pressed charged persisted : UInt32) : Buf :=
  if persisted = 0 then s else finishDemo s length pressed charged persisted

theorem rejects_stale_reply : ¬ CommitRequired staleReply := by
  intro safe
  let scratch : Buf := ⟨⟨Array.replicate arena 42⟩, by simp [ByteArray.size]⟩
  have visible : replySize (staleReply (store scratch 646 0) 36 1 0 0) ≠ 0 := by
    rw [staleReply, ite_eq_left rfl, replySize, load_at _ _ (by decide), store_at _ _ _ (by decide)]
    decide
  exact (safe _ 36 1 0 0 visible).1 rfl

open Journal LeanKey.Fast.Journal

def ReadbackRequired (finish : Buf → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → Buf) : Prop :=
  ∀ s len press (before after : Slots),
    replySize (finish s len press before.1 before.2 after.1 after.2) ≠ 0 →
    ack standardLimit before after ≠ 0

theorem provisioned_readback : ReadbackRequired completeProvisionedDemo := by
  intro s len press before after sent
  exact (provisioned_commit (s := s) (length := len) (pressed := press)
    (before := before) (after := after) sent).2.1

/-- On unchanged readback the caller forgets to invalidate the previous reply. -/
def staleProvisioned (s : Buf) (len press a b c d : UInt32) : Buf :=
  if a = c ∧ b = d then s else completeProvisionedDemo s len press a b c d

theorem rejects_stale_provisioned : ¬ ReadbackRequired staleProvisioned := by
  intro safe
  let scratch : Buf := ⟨⟨Array.replicate arena 42⟩, by simp [ByteArray.size]⟩
  apply safe (store scratch 646 0) 36 1 (1, 0) (1, 0) _ (by decide)
  rw [staleProvisioned, ite_eq_left ⟨rfl, rfl⟩, replySize, load_at _ _ (by decide),
    store_at _ _ _ (by decide)]
  decide

end Spec.Fast.Tests
