import Spec.Fast.Demo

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

end Spec.Fast.Tests
