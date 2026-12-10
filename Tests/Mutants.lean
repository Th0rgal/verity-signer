/-
  Tests.Mutants: reachability witnesses and kernel-checked refutations of the clauses of the spec.

  Every clause of `Spec` and `Spec.Wallet` has a mutant here that does not satisfy it. The kernel
  never evaluates a hash: the refutations use the length lemmas of `Spec.Signer`, small arithmetic,
  or the collision-freedom hypothesis the clause itself carries. `Tests.MutantsEmission` does the
  same for `Spec.Emission`.
-/

import Spec.Wallet

namespace LeanKey.Tests.Mutants

open LeanKey
open LeanKey.Spec

/-! ## Part 1: the clauses are reachable -/

/-- A fresh wallet of the standard profile. -/
def fresh : Wallet := { provisioned := true, profile := .standard, used := 0, reserved := 0 }

/-- A wallet whose budget is exactly the lifetime limit of the standard profile. -/
def full : Wallet := { provisioned := true, profile := .standard, used := 340000, reserved := 0 }

/-- A confirmed request of `MSG_LEN` bytes. -/
def ask : Request := { message := List.replicate MSG_LEN 0, confirmed := true }

/-- The same request, declined. -/
def declined : Request := { ask with confirmed := false }

/-- A signer that answers with a zero-length signature. -/
def stub (_ : Nat) (_ : Bytes) : Option Bytes := some []

/-- A signer that fails. -/
def dead (_ : Nat) (_ : Bytes) : Option Bytes := none

theorem okWitness_wallet_signed :
    (walletStep fresh ask stub).2 = .signed 1 [] ∧ (walletStep fresh ask stub).1.used = 1 := by
  decide

theorem okWitness_wallet_declined :
    (walletStep fresh declined stub).2 = .rejectedUserDeclined ∧
      (walletStep fresh declined stub).1 = fresh := by
  decide

theorem okWitness_wallet_exhausted :
    (walletStep full ask stub).2 = .rejectedBudgetExhausted ∧
      (walletStep full ask stub).1 = full := by
  decide

theorem okWitness_wallet_notProvisioned :
    (walletStep { fresh with provisioned := false } ask stub).2 = .rejectedNotProvisioned := by
  decide

theorem okWitness_wallet_badMessage :
    (walletStep fresh { ask with message := [] } stub).2 = .rejectedBadMessage := by
  decide

/-- Two signatures in a row carry the counter values 1 and 2. -/
theorem okWitness_counters_increase :
    (walletStep (walletStep fresh ask stub).1 ask stub).2 = .signed 2 [] := by
  decide

/-- A crash between the reservation and the signature consumes the counter value 1. -/
theorem okWitness_crash_consumes :
    (walletStep (walletStep fresh ask dead).1 ask stub).2 = .signed 2 [] := by
  decide

/-- An admitted intent. -/
def txA : Intent :=
  { chainId := 1, to := List.replicate 20 0x11, value := 10 ^ 18, nonce := 7, data := [0xde, 0xad] }

/-- The same intent with other calldata. -/
def txB : Intent := { txA with data := [0xbe, 0xef] }

/-- The same intent on another chain. -/
def txC : Intent := { txA with chainId := 11155111 }

theorem txA_admitted : Admitted txA := by unfold Admitted; decide

theorem txB_admitted : Admitted txB := by unfold Admitted; decide

theorem txC_admitted : Admitted txC := by unfold Admitted; decide

theorem okWitness_intents_admitted : Admitted txA ∧ Admitted txB ∧ Admitted txC :=
  ⟨txA_admitted, txB_admitted, txC_admitted⟩

theorem okWitness_mapping :
    (appMessage txA).length = MSG_LEN ∧ toNat ((appMessage txA).take 4) = 1 ∧
      appMessage txA ≠ appMessage txC := by
  refine ⟨appMessage_length txA, ?_, ?_⟩
  · rw [appMessage_chainId]; decide
  · exact appMessage_ne_of_chainId (by decide) (by decide) (by decide) _ _

theorem admitted_pair : ∀ tx ∈ [txA, txB], Admitted tx := by
  intro tx h
  simp at h
  rcases h with rfl | rfl
  · exact txA_admitted
  · exact txB_admitted

/-- On a footprint of two intents with distinct encodings, the signed bytes differ under the
    collision-freedom assumption. -/
theorem okWitness_footprint (hcf : CollisionFreeOn [intentBytes txA, intentBytes txB]) :
    appMessage txA ≠ appMessage txB :=
  mapping_spec.2.2.2 [txA, txB] admitted_pair hcf txA (by simp) txB (by simp) (by decide)

/-! ## Part 2: the obligations of a signed step, read off the spec -/

theorem signed_of_spec {step : Wallet → Request → (Nat → Bytes → Option Bytes) → Wallet × Outcome}
    (hSpec : WalletStepSpec step) (signer : Nat → Bytes → Option Bytes) (w : Wallet) (req : Request)
    (hb : w.budget ≤ w.profile.limit) (w' : Wallet) (c : Nat) (s : Bytes)
    (h : step w req signer = (w', .signed c s)) :
    w.provisioned = true ∧ req.confirmed = true ∧ req.message.length = MSG_LEN ∧
      c = w.budget + 1 ∧ c ≤ w'.budget ∧ w'.used = w.used + 1 ∧ signer c req.message = some s := by
  have hs := hSpec signer w req hb
  simp only [h] at hs
  exact hs.2.2.2.2.1 c s rfl

theorem bound_of_spec {step : Wallet → Request → (Nat → Bytes → Option Bytes) → Wallet × Outcome}
    (hSpec : WalletStepSpec step) (signer : Nat → Bytes → Option Bytes) (w : Wallet) (req : Request)
    (hb : w.budget ≤ w.profile.limit) (w' : Wallet) (out : Outcome)
    (h : step w req signer = (w', out)) :
    w.budget ≤ w'.budget ∧ w'.budget ≤ w'.profile.limit := by
  have hs := hSpec signer w req hb
  simp only [h] at hs
  exact ⟨hs.2.2.1, hs.2.2.2.1⟩

/-! ## Part 3: the address, the signer pair and the mapping -/

/-- `M1`: the address drops the type byte, so `WOTS_PK` and `TREE` addresses collide. -/
def mutantAddress (l t _y k a b : Nat) : Bytes := adrs l t 0 k a b

theorem refute_M1_addressDropsType :
    ¬ AddressSpec (fun l t y k a b => mutantAddress l t y k a b) := by
  intro hSpec
  have h := hSpec.2 0 0 WOTS_PK 0 0 0 0 0 TREE 0 0 0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
  exact absurd h.2.2.1 (by decide)

/-- `M2`: key generation returns an empty public key. -/
def mutantKeygenEmpty (S : Bytes) (b : Nat) : Bytes × SecretKey :=
  ([], { S := S, P := [], prf := [], root := [], b := b, kept := [], surrogates := [] })

theorem refute_M2_keygenEmpty : ¬ SignerSpec mutantKeygenEmpty sign verify := by
  intro hSpec
  exact absurd (hSpec.1 [] 10).1 (by decide)

/-- `M3`: the signer answers with the seed. -/
def mutantSignSeed (sk : SecretKey) (_ : Bytes) : Option Bytes := some sk.S

theorem refute_M3_signReturnsSeed : ¬ SignerSpec keygen mutantSignSeed verify := by
  intro hSpec
  have h := hSpec.2.1 (keygen [] 10).2 [] [] (keygen_wellFormed [] 10) (by decide) rfl
  exact absurd h.1 (by decide)

/-- `M4`: the signer answers for a message of any length. -/
def mutantSignAnyLength (sk : SecretKey) (m : Bytes) : Option Bytes :=
  if m.length = MSG_LEN then sign sk m else some (List.replicate SIG 0)

theorem refute_M4_signIgnoresLength : ¬ SignerSpec keygen mutantSignAnyLength verify := by
  intro hSpec
  have h := hSpec.2.1 (keygen [] 10).2 [] (List.replicate SIG 0) (keygen_wellFormed [] 10)
    (by decide) rfl
  exact absurd h.2 (by decide)

/-- `M5`: the verifier accepts everything. -/
def mutantVerifyAll (_ _ _ : Bytes) : Bool := true

theorem refute_M5_verifyAcceptsAll : ¬ SignerSpec keygen sign mutantVerifyAll := by
  intro hSpec
  exact absurd (hSpec.2.2 [] [] [] rfl).1 (by decide)

/-- `M6`: the signed bytes carry a fixed chain id, so the host cannot read the chain back and two
    chains sign the same bytes. -/
def mutantMessageFixedChain (tx : Intent) : Bytes := be 4 1 ++ keccak256 (intentBytes tx)

theorem refute_M6_mappingFixedChainId : ¬ MappingSpec mutantMessageFixedChain := by
  intro hSpec
  have h := hSpec.2.1 txC txC_admitted
  rw [mutantMessageFixedChain, take_left_be, toNat_be] at h
  exact absurd h (by decide)

theorem refute_M6_chainSeparation : ¬ MappingSpec mutantMessageFixedChain := by
  intro hSpec
  have h := hSpec.2.2.1 txA txC txA_admitted txC_admitted (by decide)
  exact h rfl

/-- `M7`: the wallet signs the raw encoding of the intent. -/
def mutantMessageRaw (tx : Intent) : Bytes := intentBytes tx

theorem refute_M7_mappingSignsRaw : ¬ MappingSpec mutantMessageRaw := by
  intro hSpec
  have h := hSpec.1 txA txA_admitted
  simp [mutantMessageRaw, intentBytes, txA, List.length_append, be_length, MSG_LEN] at h

/-- `M8`: the signed bytes drop the calldata. The refutation carries the collision-freedom
    hypothesis of the clause it violates. -/
def mutantMessageNoData (tx : Intent) : Bytes :=
  be 4 tx.chainId ++ keccak256 (tx.to ++ be 32 tx.value ++ be 8 tx.nonce)

theorem refute_M8_mappingDropsData (hcf : CollisionFreeOn [intentBytes txA, intentBytes txB]) :
    ¬ MappingSpec mutantMessageNoData :=
  fun hSpec => hSpec.2.2.2 [txA, txB] admitted_pair hcf txA (by simp) txB (by simp) (by decide) rfl

/-- `M16`: the one-time verifier skips the digit-sum check. The refutation carries the fact that
    the zero counter does not reach `T` on the zero inputs; `Tests.Mutants` checks it with `#guard`
    (the kernel does not evaluate Keccak). -/
def mutantWotsNoSumCheck (P : Bytes) (layer tree leaf : Nat) (M sig : Bytes) : Option Bytes :=
  let x := digits P layer tree leaf M (sig.take 4)
  let ends := (chunks (sig.drop 4) N).zipIdx.map fun (value, i) =>
    chain P layer tree leaf i value (x.getD i 0) (W - 1)
  some (th P (adrs layer tree WOTS_PK leaf) ends.flatten)

/-- The zero inputs of `M16`. -/
def zeroSig : Bytes := List.replicate (4 + V * N) 0

#guard decide ((digits [] 0 0 0 [] (zeroSig.take 4)).sum ≠ T)

theorem refute_M16_wotsNoSumCheck (hsum : (digits [] 0 0 0 [] (zeroSig.take 4)).sum ≠ T) :
    ¬ WotsDigitSpec mutantWotsNoSumCheck :=
  fun hSpec => hsum (hSpec [] 0 0 0 [] zeroSig _ rfl).1

/-! ## Part 4: the display -/

/-- `M9`: the display drops the chain id. -/
def mutantShownNoChain (tx : Intent) : Shown := ⟨0, tx.to, tx.value, tx.nonce, tx.data⟩

theorem refute_M9_displayDropsChainId :
    ¬ DisplayNonAmbiguousOn mutantShownNoChain [txA, txC] :=
  fun hSpec => hSpec txA (by simp) txC (by simp)
    (appMessage_ne_of_chainId (by decide) (by decide) (by decide) _ _) rfl

/-- `M10`: the display drops the calldata. The refutation carries the collision-freedom hypothesis
    under which the two intents sign different bytes. -/
def mutantShownNoData (tx : Intent) : Shown := ⟨tx.chainId, tx.to, tx.value, tx.nonce, []⟩

theorem refute_M10_displayDropsData (hcf : CollisionFreeOn [intentBytes txA, intentBytes txB]) :
    ¬ DisplayNonAmbiguousOn mutantShownNoData [txA, txB] :=
  fun hSpec => hSpec txA (by simp) txB (by simp) (okWitness_footprint hcf) rfl

/-! ## Part 5: the wallet step and the routing gate -/

/-- `M11`: the wallet signs without advancing its counter. -/
def mutantStepNoAdvance (w : Wallet) (req : Request) (signer : Nat → Bytes → Option Bytes) :
    Wallet × Outcome :=
  if ¬ w.provisioned then (w, .rejectedNotProvisioned)
  else if req.message.length ≠ MSG_LEN then (w, .rejectedBadMessage)
  else if ¬ req.confirmed then (w, .rejectedUserDeclined)
  else if w.profile.limit ≤ w.budget then (w, .rejectedBudgetExhausted)
  else (w, .signed (w.budget + 1) ((signer (w.budget + 1) req.message).getD []))

theorem refute_M11_noCounterAdvance : ¬ WalletStepSpec mutantStepNoAdvance := by
  intro hSpec
  have h := signed_of_spec hSpec stub fresh ask (by decide) fresh 1 [] (by decide)
  simp [fresh, -Nat.left_eq_add, -Nat.add_eq_left, -Nat.right_eq_add] at h <;> omega

/-- `M12`: the budget check is off by one: the wallet signs at the limit. -/
def mutantStepOverBudget (w : Wallet) (req : Request) (signer : Nat → Bytes → Option Bytes) :
    Wallet × Outcome :=
  if ¬ w.provisioned then (w, .rejectedNotProvisioned)
  else if req.message.length ≠ MSG_LEN then (w, .rejectedBadMessage)
  else if ¬ req.confirmed then (w, .rejectedUserDeclined)
  else if w.profile.limit < w.budget then (w, .rejectedBudgetExhausted)
  else ({ w with used := w.used + 1 }, .signed (w.budget + 1) ((signer (w.budget + 1) req.message).getD []))

theorem refute_M12_overBudget : ¬ WalletStepSpec mutantStepOverBudget := by
  intro hSpec
  have h := bound_of_spec hSpec stub full ask (by decide) { full with used := 340001 }
    (.signed 340001 []) (by decide)
  simp [full, Wallet.budget, Profile.limit] at h

/-- `M13`: the wallet signs without the confirmation of the user. -/
def mutantStepNoConfirm (w : Wallet) (req : Request) (signer : Nat → Bytes → Option Bytes) :
    Wallet × Outcome :=
  if ¬ w.provisioned then (w, .rejectedNotProvisioned)
  else if req.message.length ≠ MSG_LEN then (w, .rejectedBadMessage)
  else if w.profile.limit ≤ w.budget then (w, .rejectedBudgetExhausted)
  else ({ w with used := w.used + 1 }, .signed (w.budget + 1) ((signer (w.budget + 1) req.message).getD []))

theorem refute_M13_noConfirmation : ¬ WalletStepSpec mutantStepNoConfirm := by
  intro hSpec
  have h := signed_of_spec hSpec stub fresh declined (by decide) { fresh with used := 1 } 1 []
    (by decide)
  simp [declined, ask, -Nat.left_eq_add, -Nat.add_eq_left, -Nat.right_eq_add] at h

/-- `M14`: the routing gate ignores the parser and signs every frame of the right length. -/
def mutantRawStep (w : Wallet) (raw : Bytes) (signer : Nat → Bytes → Option Bytes) :
    Wallet × Outcome :=
  walletStep w ⟨raw, true⟩ signer

theorem refute_M14_routingBypass : ¬ RoutingGateSpec (fun _ => none) mutantRawStep := by
  intro hSpec
  have h := hSpec stub fresh (List.replicate MSG_LEN 0)
  dsimp only at h
  exact absurd h (by decide)

/-! ## Part 6: the lane order of the hash core -/

/-- `M15`: the lane mapping of the hash core is symmetric. -/
def mutantUnpackSymmetric (swap : Bool) (wEven wOdd : UInt32) : UInt64 :=
  if swap then (wEven.toUInt64 <<< 32) ||| wOdd.toUInt64
  else (wOdd.toUInt64 <<< 32) ||| wEven.toUInt64

theorem refute_M15_comboHashSymmetricLE : ¬ ComboHashLaneSpec packLane mutantUnpackSymmetric := by
  intro hSpec
  have hEq := hSpec.2 false 0xF1258F79 0x40E1DDE7
  revert hEq
  decide

end LeanKey.Tests.Mutants
