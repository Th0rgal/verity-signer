import verification.UpstreamWots
import LeanKey.Fors

set_option autoImplicit false

namespace LeanKey.Upstream

open OracleComp OracleSpec leanSphincs.Model

theorem id_bind {α β : Type} (value : Id α) (next : α → Id β) :
    (value >>= next) = next value := rfl

variable (oracle : QueryImpl RandomPermutationOracles Id)

theorem simulate_fold {α β : Type} (step : β → α → leanSphincs.Spec.Perm β)
    (initial : β) (inputs : List α) :
    simulateQ oracle (inputs.foldlM step initial) =
      inputs.foldl (fun acc item => simulateQ oracle (step acc item)) initial := by
  induction inputs generalizing initial with
  | nil => rfl
  | cons item rest previous =>
    rw [List.foldlM_cons, simulateQ_bind, id_bind, previous, List.foldl_cons]

theorem simulate_merkle (node : Nat → Nat → Bytes → leanSphincs.Spec.Perm Bytes)
    (height : Nat) (leaves : List Bytes) :
    simulateQ oracle (leanSphincs.Spec.merkle node height leaves) =
      merkle (fun level index input => simulateQ oracle (node level index input)) height leaves := by
  induction height with
  | zero => rfl
  | succ height previous =>
    rw [leanSphincs.Spec.merkle, simulateQ_bind, id_bind, previous, merkle]
    simp only [simulateQ_bind, id_bind, simulate_mapM, simulateQ_pure]
    rfl

variable (forward : ∀ state, oracle (.inr (.forward state)) = leanSphincs.Keccak.keccakF1600 state)

include forward

theorem simulate_treeNode (seed : Bytes) (layer tree level index : Nat) (input : Bytes) :
    simulateQ oracle (leanSphincs.Spec.treeNode seed layer tree level index input) =
      treeNode seed layer tree level index input :=
  simulate_th oracle forward seed _ input

theorem simulate_forsNode (seed : Bytes) (tree leaf number level index : Nat) (input : Bytes) :
    simulateQ oracle (leanSphincs.Spec.forsNode seed tree leaf number level index input) =
      forsNode seed tree leaf number level index input :=
  simulate_th oracle forward seed _ input

theorem simulate_forsSign (seed secret : Bytes) (tree leaf : Nat) (indices : List Nat) :
    simulateQ oracle (leanSphincs.Spec.forsSign seed secret tree leaf indices) =
      forsSign seed secret tree leaf indices := by
  simp only [leanSphincs.Spec.forsSign, simulateQ_bind, id_bind, simulate_fold,
    simulate_secrets oracle forward, simulate_mapM, simulate_merkle,
    simulate_forsNode oracle forward, simulate_th oracle forward, simulateQ_pure]
  rfl

end LeanKey.Upstream

#print axioms LeanKey.Upstream.simulate_forsSign
