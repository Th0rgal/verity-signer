import Spec.Fast.Journal

namespace Tests.Journal

open LeanKey.Fast.Journal Spec.Fast.Journal

theorem torn_examples :
    coherent 0 0 = true ∧ coherent 339999 340000 = true ∧
    coherent 1 1 = false ∧ coherent 7 3 = false ∧ coherent 0 4294967295 = false ∧
    coherent 340001 340000 = false := by decide

theorem max_only_accepts_torn :
    PeerIntact (41, 42) (0, 42) ∧ propose standardLimit 0 42 = 43 ∧
    ¬ Atomic standardLimit (41, 42) (0, 42) ∧ coherent 0 42 = false := by
  simp [PeerIntact, Atomic, writeSlot, target, propose, recover, coherent, standardLimit]

theorem standard_trace :
    ack standardLimit (0, 0) (0, 0) = 0 ∧
    ack standardLimit (0, 0) (1, 0) = 1 ∧
    ack standardLimit (0, 0) (0, 1) = 0 ∧
    ack standardLimit (0, 0) (1, 1) = 0 ∧
    target 1 0 = 1 ∧ ack standardLimit (1, 0) (1, 2) = 2 ∧
    propose standardLimit 1 2 = 3 ∧
    propose standardLimit 339998 339999 = 340000 ∧
    propose standardLimit 340000 339999 = 0 ∧
    propose standardLimit 0 4294967295 = 0 ∧
    propose 4294967295 4294967295 0 = 0 := by decide

def staleProposal (limit left right : UInt32) : UInt32 :=
  let charged := if left < right then left else right
  if charged < limit then charged + 1 else 0

theorem stale_reuses : ¬ NoReuse staleProposal := by
  intro safe
  have reused := safe standardLimit (0, 0) (1, 0) (1, 0)
    (.inr ⟨by decide, by decide⟩) (by decide) .now (by decide)
  exact (Nat.lt_irrefl 1) reused

end Tests.Journal
