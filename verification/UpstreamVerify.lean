import verification.UpstreamTrees
import verification.UpstreamIndex

set_option autoImplicit false

namespace LeanKey.Upstream

open OracleComp OracleSpec leanSphincs.Model

variable (oracle : QueryImpl RandomPermutationOracles Id)

theorem simulate_climb (node : Nat → Nat → Bytes → leanSphincs.Spec.Perm Bytes)
    (value : Bytes) (index : Nat) (path : List Bytes) :
    simulateQ oracle (leanSphincs.Spec.climb node value index path) =
      climb (fun level index input => simulateQ oracle (node level index input)) value index path := by
  rw [leanSphincs.Spec.climb, simulate_fold]
  rfl

variable (forward : ∀ state, oracle (.inr (.forward state)) = leanSphincs.Keccak.keccakF1600 state)

include forward

theorem simulate_wotsPkFromSig (seed : Bytes) (layer tree leaf : Nat) (message sig : Bytes) :
    simulateQ oracle (leanSphincs.Spec.wotsPkFromSig seed layer tree leaf message sig) =
      wotsPkFromSig seed layer tree leaf message sig := by
  simp only [leanSphincs.Spec.wotsPkFromSig, simulateQ_bind, id_bind,
    simulate_digits oracle forward, wotsPkFromSig,
    show leanSphincs.Spec.T = T from rfl]
  split
  · rfl
  · simp only [simulateQ_bind, id_bind, simulate_mapM, simulate_chain oracle forward,
      simulateQ_map, simulate_th oracle forward, chunks_eq leanSphincs.Spec.N (by decide)]
    rfl

theorem simulate_forsPkFromSig (seed : Bytes) (tree leaf : Nat) (indices : List Nat)
    (sig : Bytes) :
    simulateQ oracle (leanSphincs.Spec.forsPkFromSig seed tree leaf indices sig) =
      forsPkFromSig seed tree leaf indices sig := by
  simp only [leanSphincs.Spec.forsPkFromSig, simulateQ_bind, id_bind, simulate_mapM,
    simulate_climb, simulate_forsNode oracle forward, simulate_th oracle forward,
    chunks_eq leanSphincs.Spec.N (by decide),
    chunks_eq ((leanSphincs.Spec.A + 1) * leanSphincs.Spec.N) (by decide)]
  rfl

theorem simulate_verifyLayer (seed : Bytes) (index layer : Nat) (message sig : Bytes) :
    simulateQ oracle (leanSphincs.Spec.verifyLayer seed index layer message sig) =
      verifyLayer seed index layer message sig := by
  simp only [leanSphincs.Spec.verifyLayer, simulateQ_bind, id_bind,
    simulate_wotsPkFromSig oracle forward, verifyLayer,
    show leanSphincs.Spec.position = position from rfl,
    show leanSphincs.Spec.V = V from rfl, show leanSphincs.Spec.N = N from rfl]
  cases wotsPkFromSig seed layer (position index layer).1 (position index layer).2
      message (sig.take (4 + V * N)) with
  | none => rfl
  | some value =>
    simp only [simulateQ_map, simulate_climb, simulate_treeNode oracle forward,
      chunks_eq N (by decide)]
    rfl

end LeanKey.Upstream

#print axioms LeanKey.Upstream.simulate_climb
#print axioms LeanKey.Upstream.simulate_wotsPkFromSig
#print axioms LeanKey.Upstream.simulate_forsPkFromSig
#print axioms LeanKey.Upstream.simulate_verifyLayer
