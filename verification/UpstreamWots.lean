import verification.Chunks

set_option autoImplicit false

namespace LeanKey.Upstream

open OracleComp OracleSpec leanSphincs.Model

private theorem run_bind {α β : Type} (value : Id α) (next : α → Id β) :
    (value >>= next) = next value := rfl

theorem simulate_mapM {ι α β : Type} {spec : OracleSpec ι}
    (oracle : QueryImpl spec Id) (f : α → OracleComp spec β) (values : List α) :
    simulateQ oracle (values.mapM f) = values.map (fun value => simulateQ oracle (f value)) := by
  induction values with
  | nil => rfl
  | cons value rest previous =>
    simp only [List.mapM_cons, simulateQ_bind, run_bind, simulateQ_pure, previous,
      List.map_cons]
    rfl

variable (oracle : QueryImpl RandomPermutationOracles Id)
    (forward : ∀ state, oracle (.inr (.forward state)) = leanSphincs.Keccak.keccakF1600 state)

include forward

theorem simulate_wotsPk (seed secret : Bytes) (layer tree leaf : Nat) :
    simulateQ oracle (leanSphincs.Spec.wotsPk seed secret layer tree leaf) =
      LeanKey.wotsPk seed secret layer tree leaf := by
  simp only [leanSphincs.Spec.wotsPk, leanSphincs.Spec.wotsSecrets, simulateQ_bind,
    simulate_secrets oracle forward, run_bind, simulate_mapM, simulate_chain oracle forward,
    simulate_th oracle forward]
  rfl

theorem simulate_wotsSign (seed secret : Bytes) (layer tree leaf : Nat) (message : Bytes) :
    simulateQ oracle (leanSphincs.Spec.wotsSign seed secret layer tree leaf message) =
      LeanKey.wotsSign seed secret layer tree leaf message := by
  simp only [leanSphincs.Spec.wotsSign, simulateQ_bind, simulate_counter oracle forward, run_bind,
    LeanKey.wotsSign, show leanSphincs.Spec.ATTEMPTS = ATTEMPTS from rfl]
  cases LeanKey.wotsCounter seed layer tree leaf message ATTEMPTS 0 with
  | none => rfl
  | some result =>
    rcases result with ⟨counter, digits⟩
    simp only [leanSphincs.Spec.wotsSecrets, simulateQ_bind, simulate_secrets oracle forward,
      run_bind, simulate_mapM, simulate_chain oracle forward, simulateQ_pure]
    rfl

end LeanKey.Upstream

#print axioms LeanKey.Upstream.simulate_mapM
#print axioms LeanKey.Upstream.simulate_wotsPk
#print axioms LeanKey.Upstream.simulate_wotsSign
