import verification.UpstreamShake

set_option autoImplicit false

namespace LeanKey.Upstream

open OracleComp OracleSpec leanSphincs.Model

theorem forward_realizable : ∃ oracle : QueryImpl RandomPermutationOracles Id,
    ∀ state, oracle (.inr (.forward state)) = leanSphincs.Keccak.keccakF1600 state := by
  let witness : QueryImpl RandomPermutationOracles Id
    | .inl bound => (0 : Fin (bound + 1))
    | .inr (.forward state) => leanSphincs.Keccak.keccakF1600 state
    | .inr (.inverse state) => state
  exact ⟨witness, fun _ => rfl⟩

private theorem run_bind {α β : Type} (value : Id α) (next : α → Id β) :
    (value >>= next) = next value := rfl

private theorem run_map {α β : Type} (value : Id α) (map : α → β) :
    (map <$> value) = map value := rfl

variable (oracle : QueryImpl RandomPermutationOracles Id)
    (forward : ∀ state, oracle (.inr (.forward state)) = leanSphincs.Keccak.keccakF1600 state)

include forward

theorem query_eq (state : KeccakState) :
    simulateQ oracle (queryPermutation state) = Keccak.keccakF1600 state := by
  rw [queryPermutation, simulateQ_query]
  exact forward state

theorem simulate_absorb (first : UInt8) (blocks : Nat) (state : KeccakState) (data : Bytes) :
    simulateQ oracle (leanSphincs.Keccak.absorbWith queryPermutation first blocks state data) =
      Keccak.absorb first blocks state data := by
  induction blocks generalizing state data with
  | zero =>
    rw [leanSphincs.Keccak.absorbWith, leanSphincs.Keccak.absorbBlockWith, query_eq oracle forward]
    rfl
  | succ blocks previous =>
    rw [leanSphincs.Keccak.absorbWith, simulateQ_bind, leanSphincs.Keccak.absorbBlockWith,
      query_eq oracle forward]
    exact previous _ _

theorem simulate_keccak (data : Bytes) :
    simulateQ oracle (leanSphincs.Spec.keccak256 data) = LeanKey.keccak256 data := by
  rw [leanSphincs.Spec.keccak256, simulateQ_map, leanSphincs.Keccak.keccak256With,
    simulateQ_bind, simulate_absorb oracle forward]
  rfl

theorem simulate_squeeze (more : Nat) (state : KeccakState) :
    simulateQ oracle (leanSphincs.Keccak.squeezeWith queryPermutation more state) =
      leanSphincs.Keccak.squeezeWith (m := Id) leanSphincs.Keccak.keccakF1600 more state := by
  induction more generalizing state with
  | zero => rfl
  | succ more previous =>
    rw [leanSphincs.Keccak.squeezeWith, simulateQ_bind, query_eq oracle forward, run_bind,
      simulateQ_bind, previous]
    rfl

theorem simulate_shake (data : Bytes) (count : Nat) :
    simulateQ oracle (leanSphincs.Spec.shake256 data count) = LeanKey.shake256 data count := by
  rw [leanSphincs.Spec.shake256, simulateQ_map, leanSphincs.Keccak.shake256With,
    simulateQ_bind, simulate_absorb oracle forward, run_bind, simulateQ_bind,
    simulate_squeeze oracle forward, absorb_eq, LeanKey.shake256, shake256_eq]
  rfl

theorem simulate_th (seed addr input : Bytes) :
    simulateQ oracle (leanSphincs.Spec.th seed addr input) = LeanKey.th seed addr input := by
  rw [leanSphincs.Spec.th, simulateQ_map, simulate_keccak oracle forward]
  rfl

theorem simulate_chain (seed : Bytes) (layer tree leaf index : Nat) (value : Bytes)
    (start stop : Nat) :
    simulateQ oracle (leanSphincs.Spec.chain seed layer tree leaf index value start stop) =
      LeanKey.chain seed layer tree leaf index value start stop := by
  unfold leanSphincs.Spec.chain LeanKey.chain
  generalize List.range' start (stop - start) = steps
  induction steps generalizing value with
  | nil => rfl
  | cons step rest previous =>
    rw [List.foldlM_cons, simulateQ_bind, simulate_th oracle forward]
    exact previous _

open LeanKey.Fast _root_.Spec.Fast in
theorem chain_upstream (region : Region) (size : region.len.toNat = 58)
    (seed value : Bytes) (word layer tree leaf index : Nat) (arena : Buf) (start stop : UInt32)
    (seedSize : seed.length = N)
    (input : msgL arena region = seed ++ leanSphincs.Spec.adrs layer tree leanSphincs.Spec.CHAIN
      leaf index word ++ value) :
    msgL (chainF region (Nat.le_of_eq size.symm) arena start stop)
      (valR region (Nat.le_of_eq size.symm)) =
    simulateQ oracle (leanSphincs.Spec.chain seed layer tree leaf index value start.toNat stop.toNat) := by
  rw [simulate_chain oracle forward]
  exact chainF_spec region _ size seed value word layer tree leaf index _ arena start stop
    (Nat.le_refl _) seedSize input

theorem simulate_digits (seed : Bytes) (layer tree leaf : Nat) (message counter : Bytes) :
    simulateQ oracle (leanSphincs.Spec.digits seed layer tree leaf message counter) =
      LeanKey.digits seed layer tree leaf message counter := by
  rw [leanSphincs.Spec.digits, simulateQ_bind, simulateQ_map, simulate_keccak oracle forward,
    run_bind, run_map, simulateQ_pure]
  rfl

theorem simulate_counter (seed : Bytes) (layer tree leaf : Nat) (message : Bytes)
    (attempts counter : Nat) :
    simulateQ oracle (leanSphincs.Spec.wotsCounter seed layer tree leaf message attempts counter) =
      LeanKey.wotsCounter seed layer tree leaf message attempts counter := by
  induction attempts generalizing counter with
  | zero => rfl
  | succ attempts previous =>
    rw [leanSphincs.Spec.wotsCounter, simulateQ_bind, simulate_digits oracle forward,
      LeanKey.wotsCounter]
    let values := digits seed layer tree leaf message (be 4 counter)
    change simulateQ oracle (if values.sum = T then pure (some (counter, values)) else
      leanSphincs.Spec.wotsCounter seed layer tree leaf message attempts (counter + 1)) =
      if values.sum = T then some (counter, values) else
        wotsCounter seed layer tree leaf message attempts (counter + 1)
    split
    · rfl
    · exact previous _

theorem reject_exhausted_success (seed : Bytes) (layer tree leaf : Nat) (message : Bytes)
    (counter : Nat) (output : Nat × List Nat) :
    simulateQ oracle (leanSphincs.Spec.wotsCounter seed layer tree leaf message 0 counter) ≠
      some output := by
  rw [simulate_counter oracle forward, LeanKey.wotsCounter]
  exact nofun

end LeanKey.Upstream

#print axioms LeanKey.Upstream.simulate_th
#print axioms LeanKey.Upstream.simulate_shake
#print axioms LeanKey.Upstream.chain_upstream
#print axioms LeanKey.Upstream.forward_realizable
#print axioms LeanKey.Upstream.simulate_counter
#print axioms LeanKey.Upstream.reject_exhausted_success
