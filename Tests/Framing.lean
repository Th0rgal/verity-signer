import Spec.Framing

namespace LeanKey.Tests.Framing

open LeanKey.Spec

def prefixRequest (frame : Bytes) : Option Bytes :=
  parseRequest (frame.take MSG_LEN)

theorem rejects_prefixRequest : ¬ ExactFrame 36 prefixRequest := by
  intro correct
  have accepted := (correct (List.replicate 37 0) (List.replicate 36 0)).mp (by decide)
  simp at accepted

def shortRequest (frame : Bytes) : Option Bytes :=
  if frame.length ≤ MSG_LEN then some frame else none

theorem rejects_shortRequest : ¬ ExactFrame 36 shortRequest := by
  intro correct
  have accepted := (correct (List.replicate 35 0) (List.replicate 35 0)).mp (by decide)
  simp at accepted

def reversedRequest (frame : Bytes) : Option Bytes :=
  parseRequest frame.reverse

theorem rejects_reversedRequest : ¬ ExactFrame 36 reversedRequest := by
  intro correct
  let message : Bytes := 1 :: List.replicate 35 0
  have expected := (correct message message).mpr ⟨by decide +revert, rfl⟩
  exact (by decide +revert : reversedRequest message ≠ some message) expected

def uncheckedSignature (sig : Bytes) : Option Bytes := some sig

theorem rejects_uncheckedSignature : ¬ ExactFrame 5646 uncheckedSignature := by
  intro correct
  have size := ((correct (List.replicate 5645 0) _).mp rfl).1
  rw [List.length_replicate] at size
  exact (by decide : 5645 ≠ 5646) size

def staleSignature (sig : Bytes) : Option Bytes :=
  (frameSignature sig).map fun bytes => 0 :: bytes.drop 1

theorem rejects_staleSignature : ¬ ExactFrame 5646 staleSignature := by
  intro correct
  let tail : Bytes := List.replicate 5645 0
  have valid : (1 :: tail).length = 5646 := by
    rw [List.length_cons, show tail.length = 5645 from List.length_replicate]
  have accepted := (correct (1 :: tail) (0 :: tail)).mp (by
    unfold staleSignature
    rw [signature_roundtrip _ valid]
    rfl)
  have impossible : (1 : UInt8) = 0 := (List.cons.inj accepted.2).1
  exact (by decide : (1 : UInt8) ≠ 0) impossible

end LeanKey.Tests.Framing
