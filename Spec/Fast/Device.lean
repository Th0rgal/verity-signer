import LeanKey.Fast.Device
import Spec.Fast.Demo
import Spec.Fast.Journal

namespace Spec.Fast.Journal

open LeanKey.Fast LeanKey.Fast.Journal

def Released (s : Buf) (length pressed : UInt32) (before after : Slots) : Prop :=
  replySize (completeDemo s length pressed before.1 before.2 after.1 after.2) ≠ 0

theorem release_coherent {s : Buf} {length pressed : UInt32} {before after : Slots}
    (sent : Released s length pressed before after) : coherent before.1 before.2 = true := by
  unfold Released completeDemo at sent
  split at sent
  · assumption
  · exact False.elim (sent (refuse_silent s))

theorem release_commit {s : Buf} {length pressed : UInt32} {before after : Slots}
    (sent : Released s length pressed before after) :
    Atomic standardLimit before after ∧ ack standardLimit before after ≠ 0 ∧
    ack standardLimit before after = prepareDemo s length pressed before.1 before.2 ∧
    bytesAt s 500 36 = demoMessage := by
  have valid := release_coherent sent
  rw [prepareDemo, ite_eq_left valid]
  rw [Released, completeDemo, ite_eq_left valid] at sent
  have release := finish_release s length pressed (recover before.1 before.2)
    (ack standardLimit before after) sent
  refine ⟨?_, release.1, release.2.1, release.2.2.1⟩
  have nonzero := release.1
  rw [exact_readback] at nonzero
  split at nonzero
  · exact .inr ⟨nonzero, by assumption⟩
  · contradiction

theorem releases_strict {first second : Buf} {len1 len2 pressed1 pressed2 : UInt32}
    {before committed later final : Slots}
    (one : Released first len1 pressed1 before committed)
    (trace : NoRollback standardLimit committed later)
    (two : Released second len2 pressed2 later final) :
    (ack standardLimit before committed).toNat < (ack standardLimit later final).toNat := by
  obtain ⟨step, accepted, _⟩ := release_commit one
  obtain ⟨next, again, _⟩ := release_commit two
  exact acknowledged_strict step accepted trace next again

end Spec.Fast.Journal
