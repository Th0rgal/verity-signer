import verification.UpstreamDevice
import Spec.Fast.VerifyDigest

set_option autoImplicit false

namespace LeanKey.Upstream

open OracleComp OracleSpec leanSphincs.Model LeanKey.Fast _root_.Spec.Fast

variable (oracle : QueryImpl RandomPermutationOracles Id)
    (forward : ∀ state, oracle (.inr (.forward state)) = leanSphincs.Keccak.keccakF1600 state)

include forward

theorem simulate_verify (pk message sig : Bytes) :
    simulateQ oracle (leanSphincs.Spec.verify pk message sig) = verify pk message sig := by
  unfold leanSphincs.Spec.verify verify
  simp only [show leanSphincs.Spec.N = N from rfl,
    show leanSphincs.Spec.MSG_LEN = MSG_LEN from rfl,
    show leanSphincs.Spec.SIG = SIG from rfl,
    show leanSphincs.Spec.position = position from rfl,
    show leanSphincs.Spec.K = K from rfl, show leanSphincs.Spec.A = A from rfl,
    show leanSphincs.Spec.V = V from rfl]
  split
  · rfl
  · simp only [simulateQ_bind, id_bind, simulate_digest oracle forward,
      simulate_forsPkFromSig oracle forward, simulate_verifyLayer oracle forward]
    generalize verifyLayer _ _ 0 _ _ = first
    cases first with
    | none => rfl
    | some first =>
      simp only [simulateQ_bind, id_bind, simulate_verifyLayer oracle forward]
      generalize verifyLayer _ _ 1 _ _ = second
      cases second with
      | none => rfl
      | some second =>
        simp only [simulateQ_bind, id_bind, simulate_verifyLayer oracle forward]
        generalize verifyLayer _ _ 2 _ _ = third
        cases third <;> rfl

theorem verifyFull_upstream (arena : Buf) :
    verifyFullF arena = if at_ arena 646 = 0 then
      simulateQ oracle (leanSphincs.Spec.verify (bytesAt arena 432 18 ++ bytesAt arena 482 18)
        (bytesAt arena 500 36) (bytesAt arena 23000 5646)) else false := by
  rw [simulate_verify oracle forward, verifyFull_exact]

open _root_.Spec.Fast.Journal in
theorem checked_release_upstream (request : Buf) (scratch : PublicBuf) (length pressed : UInt32)
    (before after : Slots) (wire : Bytes)
    (sent : signedBytes (completeCheckedF request scratch length pressed before.1 before.2 after.1 after.2) =
      some wire) :
    enters request length pressed before after = true ∧
      simulateQ oracle (leanSphincs.Spec.verify (bytesAt request 432 18 ++ bytesAt request 482 18)
        (bytesAt request 500 36) wire) = true := by
  rw [completeChecked_refines, finishFixed] at sent
  split at sent
  · rw [releaseFixed_iff, checkFixedReply_iff, releaseCandidate_iff] at sent
    rw [simulate_verify oracle forward]
    exact ⟨sent.2.1, sent.2.2.2⟩
  · simp [signedBytes, refuse_at request 646 (by decide)] at sent

open _root_.Spec.Fast.Journal in
theorem release_verified {arena : Buf} {length pressed : UInt32} {before after : Slots}
    (sent : Released arena length pressed before after) :
    let reply := completeDemo arena length pressed before.1 before.2 after.1 after.2
    let keys := simulateQ oracle (leanSphincs.Spec.keygen (bytesAt arena 400 32) 10)
    let signature := bytesAt reply 23000 5646
    replySize reply = 5646 ∧
      simulateQ oracle (leanSphincs.Spec.sign keys.2 demoMessage) = some signature ∧
      simulateQ oracle (leanSphincs.Spec.verify keys.1 demoMessage signature) = true := by
  simp only [simulate_verify oracle forward]
  exact release_upstream oracle forward sent

end LeanKey.Upstream

#print axioms leanSphincs.Spec.verify
#print axioms LeanKey.Upstream.simulate_verify
#print axioms LeanKey.Upstream.verifyFull_upstream
#print axioms LeanKey.Upstream.checked_release_upstream
#print axioms LeanKey.Upstream.release_verified
