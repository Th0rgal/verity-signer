import verification.UpstreamKeygen
import verification.UpstreamSign
import verification.UpstreamVerify
import verification.Arena
import Spec.Fast.FixedRelease

set_option autoImplicit false

namespace LeanKey.Upstream

open OracleComp OracleSpec leanSphincs.Model LeanKey.Fast _root_.Spec.Fast

variable (oracle : QueryImpl RandomPermutationOracles Id)
    (forward : ∀ state, oracle (.inr (.forward state)) = leanSphincs.Keccak.keccakF1600 state)

include forward

open _root_.Spec.Fast.Journal in
theorem checked_sign_upstream (request : Buf) (scratch : PublicBuf) (length pressed : UInt32)
    (before after : Slots) (seed : Bytes) (layout : KeyLayout request (LeanKey.keygen seed 10).2) :
    signedBytes (completeCheckedF request scratch length pressed before.1 before.2 after.1 after.2) =
      if enters request length pressed before after then
        simulateQ oracle (do
          let keys ← leanSphincs.Spec.keygen seed 10
          leanSphincs.Spec.sign keys.2 (bytesAt request 500 36))
      else none := by
  rw [completeChecked_exact request scratch length pressed before after seed layout,
    simulateQ_bind, id_bind, simulate_keygen oracle forward, simulate_sign oracle forward]

theorem public_key_upstream (arena : Buf) :
    bytesAt (keygenF arena) 432 18 ++ bytesAt (keygenF arena) 482 18 =
      (simulateQ oracle (leanSphincs.Spec.keygen (bytesAt arena 400 32) 10)).1 := by
  rw [simulate_keygen oracle forward, public_key]

theorem keyed_sign_upstream (arena : Buf) :
    signedBytes (signF (keygenF arena)) = simulateQ oracle (do
      let keys ← leanSphincs.Spec.keygen (bytesAt arena 400 32) 10
      leanSphincs.Spec.sign keys.2 (bytesAt arena 500 36)) := by
  rw [keyed_sign, simulateQ_bind, id_bind, simulate_keygen oracle forward]
  exact (simulate_sign oracle forward _ _).symm

open _root_.Spec.Fast.Journal in
theorem dispatch_upstream (arena : Buf) (length pressed : UInt32) (before after : Slots) :
    signedBytes (completeDemo arena length pressed before.1 before.2 after.1 after.2) =
      if enters arena length pressed before after then
        simulateQ oracle (do
          let keys ← leanSphincs.Spec.keygen (bytesAt arena 400 32) 10
          leanSphincs.Spec.sign keys.2 (bytesAt arena 500 36))
      else none := by
  rw [complete_spec, ← keyed_sign_upstream oracle forward, keyed_sign]

open _root_.Spec.Fast.Journal in
theorem release_upstream {arena : Buf} {length pressed : UInt32} {before after : Slots}
    (sent : Released arena length pressed before after) :
    let reply := completeDemo arena length pressed before.1 before.2 after.1 after.2
    let keys := simulateQ oracle (leanSphincs.Spec.keygen (bytesAt arena 400 32) 10)
    let signature := bytesAt reply 23000 5646
    replySize reply = 5646 ∧
      simulateQ oracle (leanSphincs.Spec.sign keys.2 demoMessage) = some signature ∧
      LeanKey.verify keys.1 demoMessage signature = true := by
  simp only [simulate_keygen oracle forward, simulate_sign oracle forward]
  exact release_exact sent

open _root_.Spec.Fast.Journal in
theorem entire_arena (input : Buf) (length pressed : UInt32) (before after : Slots)
    (pos : Nat) (inside : pos < arena) :
    let output := completeDemo input length pressed before.1 before.2 after.1 after.2
    let message := bytesAt input 500 36
    let keys := simulateQ oracle (leanSphincs.Spec.keygen (bytesAt input 400 32) 10)
    let signature := simulateQ oracle (leanSphincs.Spec.sign keys.2 message)
    (Authorized message length pressed before after → at_ output pos = visibleByte signature pos) ∧
    (¬ Authorized message length pressed before after → at_ output pos = visibleByte none pos) := by
  dsimp only
  rw [arena_visible input length pressed before after pos inside, dispatch_upstream oracle forward,
    simulateQ_bind, id_bind]
  constructor
  · intro authorized; rw [ite_eq_left ((enters_iff ..).mpr authorized)]
  · intro denied; rw [ite_eq_right (mt (enters_iff ..).mp denied)]

end LeanKey.Upstream

#print axioms LeanKey.Upstream.keyed_sign_upstream
#print axioms LeanKey.Upstream.checked_sign_upstream
#print axioms LeanKey.Upstream.public_key_upstream
#print axioms LeanKey.Upstream.dispatch_upstream
#print axioms LeanKey.Upstream.release_upstream
#print axioms LeanKey.Upstream.entire_arena
