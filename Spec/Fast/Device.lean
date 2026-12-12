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

theorem prepared {s : Buf} {length pressed : UInt32} {before : Slots}
    (ticket : prepareDemo s length pressed before.1 before.2 ≠ 0) :
    Valid before ∧ high before < 340000 ∧
    prepareDemo s length pressed before.1 before.2 = propose standardLimit before.1 before.2 := by
  unfold prepareDemo at ticket ⊢
  split at ticket
  · rename_i valid
    rw [ite_eq_left valid]
    have nonzero : (demoTicket s length pressed (recover before.1 before.2)).toNat ≠ 0 :=
      fun zero => ticket (UInt32.toNat_inj.mp zero)
    refine ⟨(coherent_iff before).mp valid, ?_⟩
    rw [demo_ticket, recovery] at nonzero
    split at nonzero
    · rename_i ok
      refine ⟨ok.2.2.1, UInt32.toNat_inj.mp ?_⟩
      rw [demo_ticket, recovery, ite_eq_left ok, decision, ite_eq_left (show high before <
        standardLimit.toNat from ok.2.2.1)]
    · contradiction
  · contradiction

inductive History (initial : Slots) : Slots → Nat → Prop where
  | start : Valid initial → History initial initial 0
  | cut {before after attempts s length pressed} : History initial before attempts →
      prepareDemo s length pressed before.1 before.2 ≠ 0 → PeerIntact before after →
      History initial after attempts
  | attempt {before after attempts s length pressed} : History initial before attempts →
      prepareDemo s length pressed before.1 before.2 ≠ 0 → ack standardLimit before after ≠ 0 →
      History initial after (attempts + 1)

theorem lifetime {initial last : Slots} {attempts : Nat} (trace : History initial last attempts) :
    high initial + attempts ≤ 340000 ∧ (Valid last → high initial + attempts ≤ high last) := by
  induction trace with
  | start valid => exact ⟨valid.1, fun _ => Nat.le_refl _⟩
  | cut _ ticket peer prior =>
    obtain ⟨valid, room, _⟩ := prepared ticket
    refine ⟨prior.1, fun readable => ?_⟩
    have step := torn_write valid room peer ((coherent_iff _).mpr readable)
    exact Nat.le_trans (prior.2 valid) (monotone (.later .now step))
  | attempt _ ticket accepted prior =>
    have lower := prior.2 (prepared ticket).1
    have step := accepted
    rw [exact_readback] at step
    split at step
    · rename_i saved
      rcases interrupted _ _ _ (.inr ⟨step, saved⟩) with ⟨_, refused⟩ | ⟨inc, bound, _⟩
      · contradiction
      · simp only [standardLimit, UInt32.reduceToNat] at bound
        exact ⟨by omega, fun _ => by omega⟩
    · contradiction

end Spec.Fast.Journal
