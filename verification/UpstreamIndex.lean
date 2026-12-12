import verification.Oracle
import LeanKey.Scheme

set_option autoImplicit false

namespace LeanKey.Upstream

open OracleComp OracleSpec leanSphincs.Model

def liftKey (key : LeanKey.SecretKey) : leanSphincs.Spec.SecretKey :=
  { S := key.S
    P := key.P
    prf := key.prf
    root := key.root
    b := key.b
    kept := key.kept
    surrogates := key.surrogates }

variable (oracle : QueryImpl RandomPermutationOracles Id)
    (forward : ∀ state, oracle (.inr (.forward state)) = leanSphincs.Keccak.keccakF1600 state)

include forward

theorem simulate_digest (R P root message : Bytes) :
    simulateQ oracle (leanSphincs.Spec.digest R P root message) =
      LeanKey.digest R P root message := by
  rw [leanSphincs.Spec.digest, simulateQ_bind, simulate_keccak oracle forward]
  rfl

theorem simulate_randomizer (key : LeanKey.SecretKey) (message : Bytes)
    (attempts initial : Nat) :
    simulateQ oracle (leanSphincs.Spec.randomizer (liftKey key) message attempts initial) =
      LeanKey.randomizer key message attempts initial := by
  induction attempts generalizing initial with
  | zero => rfl
  | succ attempts previous =>
    rw [leanSphincs.Spec.randomizer, simulateQ_bind, simulate_digest oracle forward,
      LeanKey.randomizer]
    let result := LeanKey.digest (be N initial) key.P key.root message
    change simulateQ oracle (if (position result.1 2).2 < 2 ^ key.b then
      pure (some (be N initial, result.1, result.2)) else
      leanSphincs.Spec.randomizer (liftKey key) message attempts
        ((initial + 1) % 2 ^ (8 * N))) =
      if (position result.1 2).2 < 2 ^ key.b then
        some (be N initial, result.1, result.2) else
        LeanKey.randomizer key message attempts ((initial + 1) % 2 ^ (8 * N))
    split
    · rfl
    · exact previous _

end LeanKey.Upstream

#print axioms LeanKey.Upstream.liftKey
#print axioms LeanKey.Upstream.simulate_digest
#print axioms LeanKey.Upstream.simulate_randomizer
