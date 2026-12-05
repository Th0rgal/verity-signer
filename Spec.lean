/-
  Spec.lean — Top-level observable specifications for LeanKey.

  Written in plain idiomatic Lean 4 (`formal-specs` Summit criteria):
  1. Exact wire-size & RRAM cache footprint identities for parameterized `Params`.
  2. WOTS+C target-sum validity (`wotsTargetSumValid`).
  3. Hardware wallet state-transition contract (`WalletStepSpec`): mutually
     exclusive success vs. rejection branches, monotonic one-way signature
     counter progression (no rollback / no budget overrun), and physical user
     confirmation requirement.
  4. Confirmation-screen non-ambiguity (`DisplayInjectiveOn`): distinct
     transaction digests never render identical user confirmation summaries.
-/

import LeanKey.Params

namespace LeanKey.Spec

/-! ## 1. Parameter & Footprint Sanity Identities -/

theorem leanSphincsS_sigBytes :
    Params.leanSphincsS_Light.singleLayerSigBytes = 4164 := by
  decide

theorem leanSphincsF_sigBytes :
    Params.leanSphincsF_Light.singleLayerSigBytes = 4660 := by
  decide

theorem leanSphincs_sigBytes :
    Params.leanSphincs_Light.singleLayerSigBytes = 5684 := by
  decide

theorem leanSphincsS_light_cache_fits_16KiB :
    Params.leanSphincsS_Light.cachedNodeCount = 1024 ∧
    Params.leanSphincsS_Light.cachedSubtreeBytes = 16384 := by
  decide

theorem leanSphincsS_standard_cache_fits_1MiB :
    Params.leanSphincsS_Standard.cachedNodeCount = 65535 ∧
    Params.leanSphincsS_Standard.cachedSubtreeBytes = 1048560 ∧
    Params.leanSphincsS_Standard.cachedSubtreeBytes ≤ 1048576 := by
  decide

/-! ## 2. WOTS+C Digit-Sum Constraint -/

/-- A vector of `l` base-`w` digits satisfies the WOTS+C compression constraint
    for `p : Params` iff every digit is `< p.w` and their sum equals `p.swn`. -/
def wotsDigitsValid (p : Params) (digits : List Nat) : Prop :=
  digits.length = p.l ∧
  (∀ d ∈ digits, d < p.w) ∧
  digits.sum = p.swn

/-! ## 3. Hardware Wallet Signing State Machine & Fault/Budget Safety -/

/-- Observable state of a provisioned LeanKey device in RRAM + one-way counters. -/
structure WalletState where
  provisioned : Bool
  /-- Monotonic hardware one-way counter value tracking signatures emitted. -/
  sigCounter : Nat
  /-- Root public key (`pkSeed ‖ pkRoot`) committed at provisioning. -/
  publicKey : ByteArray

/-- Explicit signing request arriving over USB CDC-ACM + physical button state. -/
structure SignRequest where
  txPayload : ByteArray
  userConfirmedButton : Bool

/-- Disjoint outcome of a hardware signing step. -/
inductive SignOutcome where
  | signed (sig : ByteArray)
  | rejectedNotProvisioned
  | rejectedUserDeclined
  | rejectedBudgetExhausted
  deriving DecidableEq

/-- Observable transition contract for `signStep : Params → WalletState → SignRequest → WalletState × SignOutcome`.
    Enforces:
    - Root public key immutability across signing steps;
    - Strict monotonic counter increment (`sigCounter' = sigCounter + 1`) BEFORE/WITH signature emission;
    - Zero state mutation on any rejected request;
    - Hard signature-budget enforcement (`sigCounter < p.maxSignatureBudget`) and physical button confirmation. -/
def WalletStepSpec
    (p : Params)
    (signStep : WalletState → SignRequest → WalletState × SignOutcome) : Prop :=
  ∀ (s : WalletState) (req : SignRequest),
    let (s', out) := signStep s req
    s'.provisioned = s.provisioned ∧
    s'.publicKey = s.publicKey ∧
    match out with
    | .signed sig =>
        s.provisioned = true ∧
        req.userConfirmedButton = true ∧
        s.sigCounter < p.maxSignatureBudget ∧
        s'.sigCounter = s.sigCounter + 1 ∧
        sig.size = p.singleLayerSigBytes
    | .rejectedNotProvisioned =>
        s.provisioned = false ∧ s'.sigCounter = s.sigCounter
    | .rejectedUserDeclined =>
        s.provisioned = true ∧ req.userConfirmedButton = false ∧ s'.sigCounter = s.sigCounter
    | .rejectedBudgetExhausted =>
        s.provisioned = true ∧ req.userConfirmedButton = true ∧
        p.maxSignatureBudget ≤ s.sigCounter ∧ s'.sigCounter = s.sigCounter

/-- Derived safety corollary: under `WalletStepSpec`, the hardware counter never
    decreases and never exceeds `maxSignatureBudget` from a within-budget state. -/
theorem counter_monotone_and_bounded
    (p : Params)
    (signStep : WalletState → SignRequest → WalletState × SignOutcome)
    (hSpec : WalletStepSpec p signStep)
    (s : WalletState) (req : SignRequest)
    (hBounded : s.sigCounter ≤ p.maxSignatureBudget) :
    let (s', _) := signStep s req
    s.sigCounter ≤ s'.sigCounter ∧ s'.sigCounter ≤ p.maxSignatureBudget := by
  have h := hSpec s req
  dsimp only at h ⊢
  rcases h with ⟨_, _, hOut⟩
  cases hCase : (signStep s req).2 <;> simp only [hCase] at hOut
  · rcases hOut with ⟨_, _, hLt, hInc, _⟩
    omega
  · rcases hOut with ⟨_, hEq⟩
    omega
  · rcases hOut with ⟨_, _, hEq⟩
    omega
  · rcases hOut with ⟨_, _, _, hEq⟩
    omega

/-! ## 4. Confirmation Display Non-Ambiguity (Scoped to Admitted Transactions) -/

/-- Scoped display non-ambiguity (`Kohaku` confirmation-screen invariant):
    for any two admitted transactions whose signing digests differ, the rendered
    confirmation summary shown to the user must also differ. -/
def DisplayNonAmbiguousOn
    {Tx Summary Digest : Type}
    (admitted : Tx → Prop)
    (txDigest : Tx → Digest)
    (renderDisplay : Tx → Summary) : Prop :=
  ∀ tx₁ tx₂, admitted tx₁ → admitted tx₂ →
    txDigest tx₁ ≠ txDigest tx₂ → renderDisplay tx₁ ≠ renderDisplay tx₂

end LeanKey.Spec
