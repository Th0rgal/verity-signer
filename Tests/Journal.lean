import Spec.Fast.Dispatch

namespace Tests.Journal

open LeanKey.Fast.Journal Spec.Fast.Journal

theorem reject_blank_or_swapped :
    decodeDemo 0 0 0 0 0 0 0 0 0 = 0xffffffff ∧
    decodeDemo 1 0x4c4b1a00 340000 0xe32e9144 0xb13743d2 0x724a6a5f 0x0a66a7f5 0 0xffffffff =
      0xffffffff := by decide

private theorem fixture_byte {size pos : Nat} (data : Nat → UInt8) (inside : pos < size) :
    ((List.range size).map data).toArray.getD pos 0 = data pos := by
  have fits : pos < ((List.range size).map data).toArray.size := by simpa using inside
  rw [Array.getD, dite_eq_left fits]
  change ((List.range size).map data).toArray[pos] = _
  rw [List.getElem_toArray, List.getElem_map, List.getElem_range]

open LeanKey.Fast Spec.Fast in
theorem final_attempt : History (339998, 339999) (340000, 339999) 1 ∧
    ¬ History (339998, 339999) (340000, 339999) 2 ∧
    ∃ visit, Serialized (339998, 339999) [visit] ∧ entries (339998, 339999) [visit] = 1 ∧
      entries (339998, 339999) [{visit with invoked := none}] = 0 := by
  let fixture : Buf := ⟨⟨((List.range arena).map (fun pos => UInt8.ofNat (160 + (pos - 500)))).toArray⟩,
    by simp [ByteArray.size]⟩
  have message : matchesDemo fixture 0 = true := by
    rw [matchesDemo_iff]
    intro pos _ bound
    have inside : 500 + pos < arena := by unfold arena; omega
    simp only [at_, fixture, fixture_byte _ inside, Nat.add_sub_cancel_left]
  have charged : prepareDemo fixture 36 1 339998 339999 = 340000 := by
    rw [prepareDemo, ite_eq_left (by decide), demoTicket, ite_eq_left (by decide), ite_eq_left message]
    decide
  have ticket : prepareDemo fixture 36 1 339998 339999 ≠ 0 := by rw [charged]; decide
  let visit : Visit := ⟨fixture, 36, 1, (340000, 339999), some fixture⟩
  have entered : entries (339998, 339999) [visit] = 1 := by
    simp only [entries, Visit.count, visit, enters, charged]; decide
  refine ⟨?_, ?_, visit, ?_, entered, rfl⟩
  · exact .attempt (.start (by apply (coherent_iff _).mp; decide)) ticket (by decide)
  · intro twice
    exact (by decide : ¬ high (339998, 339999) + 2 ≤ 340000) (lifetime twice).1
  · refine .next ticket (by rfl) ?_ .done
    intro loaded same
    have eq : fixture = loaded := Option.some.inj same
    subst loaded
    exact fun _ _ _ => rfl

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
