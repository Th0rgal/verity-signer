import verification.UpstreamTrees
import verification.UpstreamIndex

set_option autoImplicit false

namespace LeanKey.Upstream

open OracleComp OracleSpec leanSphincs.Model

variable (oracle : QueryImpl RandomPermutationOracles Id)
    (forward : ∀ state, oracle (.inr (.forward state)) = leanSphincs.Keccak.keccakF1600 state)

include forward

theorem simulate_keygen (seed : Bytes) (height : Nat) :
    simulateQ oracle (leanSphincs.Spec.keygen seed height) =
      ((LeanKey.keygen seed height).1, liftKey (LeanKey.keygen seed height).2) := by
  unfold leanSphincs.Spec.keygen LeanKey.keygen
  split <;> simp only [simulateQ_bind, id_bind, simulate_shake oracle forward,
    simulate_mapM, simulate_wotsPk oracle forward, simulate_merkle,
    simulate_treeNode oracle forward, simulate_secrets oracle forward,
    simulate_fold, simulateQ_pure, liftKey] <;> rfl

end LeanKey.Upstream

#print axioms LeanKey.Upstream.simulate_keygen
