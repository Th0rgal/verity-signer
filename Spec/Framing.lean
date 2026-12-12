import LeanKey.Framing

namespace LeanKey.Spec

def ExactFrame (size : Nat) (process : Bytes → Option Bytes) : Prop :=
  ∀ input output, process input = some output ↔ input.length = size ∧ input = output

theorem request_exact : ExactFrame 36 parseRequest := by
  intro input output
  unfold parseRequest
  split <;> simp_all [MSG_LEN]

theorem signature_exact : ExactFrame 5646 frameSignature := by
  intro input output
  have size : SIG = 5646 := by decide
  unfold frameSignature
  rw [size]
  split <;> simp_all

theorem request_roundtrip (message : Bytes) (valid : message.length = 36) :
    parseRequest message = some message :=
  (request_exact message message).mpr ⟨valid, rfl⟩

theorem signature_roundtrip (sig : Bytes) (valid : sig.length = 5646) :
    frameSignature sig = some sig :=
  (signature_exact sig sig).mpr ⟨valid, rfl⟩

theorem request_rejected (frame : Bytes) : parseRequest frame = none ↔ frame.length ≠ 36 := by
  unfold parseRequest
  split <;> simp_all [MSG_LEN]

theorem signature_rejected (sig : Bytes) : frameSignature sig = none ↔ sig.length ≠ 5646 := by
  have size : SIG = 5646 := by decide
  simp [frameSignature, size]

end LeanKey.Spec
