import verification.UpstreamTrees
import verification.UpstreamIndex

set_option autoImplicit false

namespace LeanKey.Upstream

open OracleComp OracleSpec leanSphincs.Model

variable (oracle : QueryImpl RandomPermutationOracles Id)
    (forward : ∀ state, oracle (.inr (.forward state)) = leanSphincs.Keccak.keccakF1600 state)

include forward

theorem simulate_layer (key : SecretKey) (index layer : Nat) (message : Bytes) :
    simulateQ oracle (leanSphincs.Spec.signLayer (liftKey key) index layer message) =
      signLayer key index layer message := by
  simp only [leanSphincs.Spec.signLayer, simulateQ_bind, id_bind, simulate_wotsSign oracle forward,
    signLayer, liftKey, show leanSphincs.Spec.position = position from rfl]
  cases wotsSign key.P key.S layer (position index layer).1 (position index layer).2 message with
  | none => rfl
  | some signature =>
    by_cases lower : layer < 2
    · simp only [ite_eq_left lower, simulateQ_bind, id_bind, simulate_mapM,
        simulate_wotsPk oracle forward, simulate_merkle, simulate_treeNode oracle forward,
        simulateQ_pure]
      rfl
    · simp only [ite_eq_right lower, simulateQ_pure]
      rfl

theorem simulate_sign (key : SecretKey) (message : Bytes) :
    simulateQ oracle (leanSphincs.Spec.sign (liftKey key) message) = sign key message := by
  rw [leanSphincs.Spec.sign, sign]
  by_cases wrong : message.length ≠ MSG_LEN
  · rw [ite_eq_left (show message.length ≠ leanSphincs.Spec.MSG_LEN from wrong), ite_eq_left wrong]
    rfl
  rw [ite_eq_right (show ¬ message.length ≠ leanSphincs.Spec.MSG_LEN from wrong), ite_eq_right wrong]
  simp only [simulateQ_bind, id_bind, simulate_keccak oracle forward, simulate_randomizer oracle forward,
    show leanSphincs.Spec.toNat = toNat from rfl, show leanSphincs.Spec.N = N from rfl,
    show leanSphincs.Spec.FRAME = FRAME from rfl, show leanSphincs.Spec.ATTEMPTS = ATTEMPTS from rfl,
    show (liftKey key).prf = key.prf from rfl, show (liftKey key).P = key.P from rfl]
  cases randomizer key message ATTEMPTS (toNat ((keccak256 (key.prf ++ key.P ++ FRAME ++ message)).take N)) with
  | none => rfl
  | some result =>
    obtain ⟨randomness, index, indices⟩ := result
    simp only [simulateQ_bind, id_bind, simulate_forsSign oracle forward,
      show leanSphincs.Spec.position = position from rfl,
      show (liftKey key).S = key.S from rfl, simulate_layer oracle forward]
    generalize forsSign key.P key.S (position index 0).1 (position index 0).2 indices = opening
    obtain ⟨root, proof⟩ := opening
    cases signLayer key index 0 root with
    | none => rfl
    | some first =>
      obtain ⟨sig0, next⟩ := first
      simp only [simulateQ_bind, id_bind, simulate_layer oracle forward]
      cases signLayer key index 1 next with
      | none => rfl
      | some second =>
        obtain ⟨sig1, top⟩ := second
        simp only [simulateQ_bind, id_bind, simulate_layer oracle forward]
        cases signLayer key index 2 top with
        | none => rfl
        | some last => cases last; rfl

end LeanKey.Upstream

#print axioms LeanKey.Upstream.simulate_sign
