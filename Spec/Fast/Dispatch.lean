import Spec.Fast.Device

namespace Spec.Fast.Journal

open LeanKey.Fast LeanKey.Fast.Journal

theorem seed_frame {packet loaded : Buf} (seed : Out 400 32 packet loaded)
    (length pressed : UInt32) (before : Slots) :
    prepareDemo loaded length pressed before.1 before.2 =
      prepareDemo packet length pressed before.1 before.2 := by
  unfold prepareDemo
  split
  · apply UInt32.toNat_inj.mp
    rw [demo_ticket, demo_ticket, seed.bytesAt (by decide) (.inr (by decide))]
  · rfl

def enters (loaded : Buf) (length pressed : UInt32) (before after : Slots) : Bool :=
  let ticket := prepareDemo loaded length pressed before.1 before.2
  decide (ticket ≠ 0 ∧ ack standardLimit before after = ticket)

theorem dispatch (loaded : Buf) (length pressed : UInt32) (before after : Slots) :
    completeDemo loaded length pressed before.1 before.2 after.1 after.2 =
    if enters loaded length pressed before after then
      let keyed := keygenF loaded
      if load keyed 646 ≠ 0 then refuseDemo keyed else
        let signed := signF keyed
        if load signed 646 ≠ 0 then refuseDemo signed else sealReply signed
    else refuseDemo loaded := by
  unfold completeDemo enters prepareDemo
  split <;> simp only [finishDemo, ack, decide_eq_true_eq, ne_eq, not_true_eq_false,
    false_and, ite_false]
  symm
  split
  · rename_i yes; rw [ite_eq_left (of_decide_eq_true yes)]
  · rename_i no; rw [ite_eq_right (fun test => no (decide_eq_true test))]

theorem missing_ack {packet loaded : Buf} (seed : Out 400 32 packet loaded)
    (length pressed : UInt32) (before after : Slots)
    (bad : ¬ (ack standardLimit before after ≠ 0 ∧ ack standardLimit before after =
      prepareDemo packet length pressed before.1 before.2)) :
    completeDemo loaded length pressed before.1 before.2 after.1 after.2 = refuseDemo loaded := by
  rw [dispatch, ite_eq_right]
  simp only [enters, seed_frame seed, decide_eq_true_eq]
  rintro ⟨nonzero, same⟩
  exact bad ⟨same.symm ▸ nonzero, same⟩

structure Visit where
  packet : Buf
  length : UInt32
  pressed : UInt32
  after : Slots
  invoked : Option Buf

def Visit.count (visit : Visit) (before : Slots) : Nat :=
  match visit.invoked with
  | none => 0
  | some loaded => if enters loaded visit.length visit.pressed before visit.after then 1 else 0

def entries : Slots → List Visit → Nat
  | _, [] => 0
  | before, visit :: rest => visit.count before + entries visit.after rest

inductive Serialized : Slots → List Visit → Prop where
  | done {before} : Serialized before []
  | next {before visit rest} :
      prepareDemo visit.packet visit.length visit.pressed before.1 before.2 ≠ 0 →
      PeerIntact before visit.after →
      (∀ loaded, visit.invoked = some loaded → Out 400 32 visit.packet loaded) →
      Serialized visit.after rest → Serialized before (visit :: rest)

theorem execution_bound {initial before : Slots} {attempts : Nat} {visits : List Visit}
    (prior : History initial before attempts) (run : Serialized before visits) :
    high initial + attempts + entries before visits ≤ 340000 := by
  induction run generalizing attempts with
  | done => exact (lifetime prior).1
  | @next before visit rest ticket peer seed _ later =>
    have skipped := later (History.cut prior ticket peer)
    rw [entries, Visit.count]
    cases called : visit.invoked with
    | none => simpa using skipped
    | some loaded =>
      simp only
      split
      · rename_i passed
        simp only [enters, decide_eq_true_eq, seed_frame (seed loaded called)] at passed
        have accepted := passed.2.symm ▸ ticket
        have charged := later (History.attempt prior ticket accepted)
        omega
      · simpa using skipped

end Spec.Fast.Journal
