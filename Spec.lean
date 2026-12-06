/-
  Spec.lean: Top-level observable specifications for LeanKey (`formal-specs` Summit criteria).
-/

import LeanKey.Params

namespace LeanKey.Spec

/-! ## 1. Wire Sizes, Field Offsets, Verifier Cost & RRAM Cache Footprints -/

theorem leanSphincsS_wire_layout :
    Params.leanSphincsS_Light.offRho = 0 ∧ Params.leanSphincsS_Light.offFors = 16 ∧
    Params.leanSphincsS_Light.offCounter = 2720 ∧ Params.leanSphincsS_Light.offWots = 2724 ∧
    Params.leanSphincsS_Light.offAuth = 3748 ∧ Params.leanSphincsS_Light.sigBytes = 4164 := by decide
theorem leanSphincsS_sigBytes :
    Params.leanSphincsS_Light.sigBytes = 4164 ∧ Params.leanSphincsS_Standard.sigBytes = 4164 := by decide
theorem leanSphincsF_sigBytes : Params.leanSphincsF_Light.sigBytes = 4660 := by decide
theorem leanSphincs_sigBytes : Params.leanSphincs_Light.sigBytes = 5684 := by decide
theorem leanSphincsS_verify_cost :
    Params.leanSphincsS_Light.verifyCalls = 249 ∧ Params.leanSphincsS_Light.verifyPerms = 259 ∧
    Params.leanSphincsS_Standard.verifyCalls = 249 ∧ Params.leanSphincsS_Standard.verifyPerms = 259 := by decide
theorem leanSphincsF_verify_cost :
    Params.leanSphincsF_Light.verifyCalls = 279 ∧
    Params.leanSphincsF_Light.verifyPerms = 290 := by decide
theorem leanSphincs_verify_cost :
    Params.leanSphincs_Light.verifyCalls = 342 ∧
    Params.leanSphincs_Light.verifyPerms = 354 := by decide
theorem leanSphincsS_light_cache_fits_16KiB :
    Params.leanSphincsS_Light.cachedNodeCount = 1024 ∧
    Params.leanSphincsS_Light.cachedSubtreeBytes = 16384 := by decide
theorem leanSphincsS_standard_cache_fits_1MiB :
    Params.leanSphincsS_Standard.cachedNodeCount = 65535 ∧
    Params.leanSphincsS_Standard.cachedSubtreeBytes = 1048560 ∧
    Params.leanSphincsS_Standard.cachedSubtreeBytes ≤ 1048576 := by decide

/-! ## 2. 16-Byte Address, FORS B-01 Domain Separation & Trace-Scoped Collision-Freeness -/

/-- `leanSphincs` 16-byte tweak address (`LE32(lo) || LE24(hi) || (t | step << 5) || 0^8`). -/
def encodeAddress16 (t step hi lo : Nat) : List UInt8 :=
  [ UInt8.ofNat (lo % 256), UInt8.ofNat ((lo / 256) % 256),
    UInt8.ofNat ((lo / 65536) % 256), UInt8.ofNat ((lo / 16777216) % 256),
    UInt8.ofNat (hi % 256), UInt8.ofNat ((hi / 256) % 256),
    UInt8.ofNat ((hi / 65536) % 256), UInt8.ofNat ((t % 32) + 32 * (step % 8)),
    0, 0, 0, 0, 0, 0, 0, 0 ]

theorem encodeAddress16_test_vector :
    encodeAddress16 10 5 0x123456 0x89abcdef =
      [0xef, 0xcd, 0xab, 0x89, 0x56, 0x34, 0x12, 0xaa, 0, 0, 0, 0, 0, 0, 0, 0] := by decide
def forsPos (k l j : Nat) : Nat := k + 32 * l + 512 * j
theorem forsPos_injective
    {k₁ l₁ j₁ k₂ l₂ j₂ : Nat}
    (hk₁ : k₁ < 32) (hl₁ : l₁ < 16) (hj₁ : j₁ < 4096)
    (hk₂ : k₂ < 32) (hl₂ : l₂ < 16) (hj₂ : j₂ < 4096)
    (hEq : forsPos k₁ l₁ j₁ = forsPos k₂ l₂ j₂) :
    k₁ = k₂ ∧ l₁ = l₂ ∧ j₁ = j₂ := by
  have _ : j₁ < 4096 ∧ j₂ < 4096 := ⟨hj₁, hj₂⟩
  unfold forsPos at hEq
  exact ⟨by omega, by omega, by omega⟩
def ForsTupleBounded (leafIdx k l j : Nat) : Prop :=
  leafIdx < 2 ^ 32 ∧ k < 32 ∧ l < 16 ∧ j < 4096

def ForsAddressSpec (forsAddr : Nat → Nat → Nat → Nat → List UInt8) : Prop :=
  (∀ leafIdx k l j, ForsTupleBounded leafIdx k l j →
    (forsAddr leafIdx k l j).length = 16 ∧ (forsAddr leafIdx k l j)[7]? = some 8) ∧
  (∀ leafIdx₁ k₁ l₁ j₁ leafIdx₂ k₂ l₂ j₂,
    ForsTupleBounded leafIdx₁ k₁ l₁ j₁ → ForsTupleBounded leafIdx₂ k₂ l₂ j₂ →
    forsAddr leafIdx₁ k₁ l₁ j₁ = forsAddr leafIdx₂ k₂ l₂ j₂ →
    leafIdx₁ = leafIdx₂ ∧ k₁ = k₂ ∧ l₁ = l₂ ∧ j₁ = j₂)

theorem forsAddress_injective
    {leafIdx₁ k₁ l₁ j₁ leafIdx₂ k₂ l₂ j₂ : Nat}
    (hL₁ : leafIdx₁ < 2 ^ 32) (hk₁ : k₁ < 32) (hl₁ : l₁ < 16) (hj₁ : j₁ < 4096)
    (hL₂ : leafIdx₂ < 2 ^ 32) (hk₂ : k₂ < 32) (hl₂ : l₂ < 16) (hj₂ : j₂ < 4096)
    (hEq : encodeAddress16 8 0 (forsPos k₁ l₁ j₁) leafIdx₁ =
           encodeAddress16 8 0 (forsPos k₂ l₂ j₂) leafIdx₂) :
    leafIdx₁ = leafIdx₂ ∧ k₁ = k₂ ∧ l₁ = l₂ ∧ j₁ = j₂ := by
  have h0 := congrArg (fun xs => (xs[0]?.getD 0).toNat) hEq
  have h1 := congrArg (fun xs => (xs[1]?.getD 0).toNat) hEq
  have h2 := congrArg (fun xs => (xs[2]?.getD 0).toNat) hEq
  have h3 := congrArg (fun xs => (xs[3]?.getD 0).toNat) hEq
  have h4 := congrArg (fun xs => (xs[4]?.getD 0).toNat) hEq
  have h5 := congrArg (fun xs => (xs[5]?.getD 0).toNat) hEq
  have h6 := congrArg (fun xs => (xs[6]?.getD 0).toNat) hEq
  simp only [encodeAddress16, forsPos, List.getElem?_cons_zero, List.getElem?_cons_succ,
             Option.getD_some, UInt8.toNat_ofNat', Nat.reducePow] at h0 h1 h2 h3 h4 h5 h6
  exact ⟨by omega, by omega, by omega, by omega⟩

structure HashDomain where
  pkSeed : List UInt8
  adrs16 : List UInt8
  payload : List UInt8
  deriving DecidableEq, Repr

/-- Finite trace-scoped collision-freeness (never universal hash injectivity). -/
def CollisionFreeOn {α β : Type} (hash : α → β) (trace : List α) : Prop :=
  ∀ ⦃x⦄, x ∈ trace → ∀ ⦃y⦄, y ∈ trace → hash x = hash y → x = y

/-! ## 3. WOTS+C Digit-Sum Validity & Constant Verification Chain Steps -/

def wotsDigitsValid (p : Params) (digits : List Nat) : Prop :=
  digits.length = p.l ∧ (∀ d ∈ digits, d < p.w) ∧ digits.sum = p.swn

def WotsCheckSpec (p : Params) (checkDigits : List Nat → Bool) : Prop :=
  ∀ digits : List Nat, checkDigits digits = true ↔ wotsDigitsValid p digits

private theorem map_sub_sum_add_sum (m : Nat) :
    ∀ (xs : List Nat), (∀ d ∈ xs, d ≤ m) →
      (xs.map (fun d => m - d)).sum + xs.sum = xs.length * m
  | [], _ => by simp
  | x :: xs, h => by
      have hx : x ≤ m := h x (by simp)
      have ih := map_sub_sum_add_sum m xs (fun d hd => h d (by simp [hd]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hMul : (xs.length + 1) * m = xs.length * m + m := Nat.succ_mul xs.length m
      omega

theorem wots_verify_steps_constant
    (p : Params) (digits : List Nat) (hw : p.w > 0) (hValid : wotsDigitsValid p digits) :
    (digits.map (fun d => (p.w - 1) - d)).sum = p.l * (p.w - 1) - p.swn := by
  rcases hValid with ⟨hLen, hBound, hSum⟩
  have hAdd := map_sub_sum_add_sum (p.w - 1) digits (fun d hd => by have := hBound d hd; omega)
  rw [hLen, hSum] at hAdd; omega

theorem leanSphincsS_wots_verify_steps_eq_64
    (digits : List Nat) (hValid : wotsDigitsValid Params.leanSphincsS_Light digits) :
    (digits.map (fun d => 3 - d)).sum = 64 :=
  wots_verify_steps_constant Params.leanSphincsS_Light digits (by decide) hValid

/-! ## 4. Hardware Wallet Signing State Machine & Two-Phase Counter Fault Safety -/

structure WalletState where
  provisioned : Bool
  sigCounter : Nat
  publicKey : ByteArray
  deriving DecidableEq

structure SignRequest where
  txPayload : ByteArray
  userConfirmedButton : Bool
  deriving DecidableEq

inductive SignOutcome where
  | signed (sig : ByteArray)
  | rejectedNotProvisioned
  | rejectedUserDeclined
  | rejectedBudgetExhausted
  deriving DecidableEq

def WalletStepSpec
    (p : Params) (signStep : WalletState → SignRequest → WalletState × SignOutcome) : Prop :=
  ∀ (s : WalletState) (req : SignRequest),
    let (s', out) := signStep s req
    s'.provisioned = s.provisioned ∧ s'.publicKey = s.publicKey ∧
    match out with
    | .signed sig =>
        s.provisioned = true ∧ req.userConfirmedButton = true ∧
        s.sigCounter < p.maxSignatureBudget ∧ s'.sigCounter = s.sigCounter + 1 ∧
        sig.size = p.sigBytes
    | .rejectedNotProvisioned => s.provisioned = false ∧ s'.sigCounter = s.sigCounter
    | .rejectedUserDeclined =>
        s.provisioned = true ∧ req.userConfirmedButton = false ∧ s'.sigCounter = s.sigCounter
    | .rejectedBudgetExhausted =>
        s.provisioned = true ∧ req.userConfirmedButton = true ∧
        p.maxSignatureBudget ≤ s.sigCounter ∧ s'.sigCounter = s.sigCounter

theorem counter_monotone_and_bounded
    (p : Params) (signStep : WalletState → SignRequest → WalletState × SignOutcome)
    (hSpec : WalletStepSpec p signStep) (s : WalletState) (req : SignRequest)
    (hBounded : s.sigCounter ≤ p.maxSignatureBudget) :
    let (s', _) := signStep s req
    s.sigCounter ≤ s'.sigCounter ∧ s'.sigCounter ≤ p.maxSignatureBudget := by
  rcases hSpec s req with ⟨_, _, hOut⟩
  dsimp only at hOut ⊢
  cases hCase : (signStep s req).2 <;> simp only [hCase] at hOut
  · rcases hOut with ⟨_, _, _, _, _⟩
    exact ⟨by omega, by omega⟩
  · exact ⟨Nat.le_of_eq hOut.2.symm, hOut.2 ▸ hBounded⟩
  · exact ⟨Nat.le_of_eq hOut.2.2.symm, hOut.2.2 ▸ hBounded⟩
  · exact ⟨Nat.le_of_eq hOut.2.2.2.symm, hOut.2.2.2 ▸ hBounded⟩

inductive CommitOutcome where
  | committed (reservedIdx : Nat)
  | rejectedNotProvisioned
  | rejectedUserDeclined
  | rejectedBudgetExhausted
  | faultBeforeCommit
  deriving DecidableEq

inductive TwoPhaseOutcome where
  | signed (usedIdx : Nat) (sig : ByteArray)
  | rejectedNotProvisioned
  | rejectedUserDeclined
  | rejectedBudgetExhausted
  | abortedNoSig
  deriving DecidableEq

def runTwoPhase
    (commitCounter : WalletState → SignRequest → WalletState × CommitOutcome)
    (computeSig : WalletState → SignRequest → Nat → Option ByteArray)
    (s : WalletState) (req : SignRequest) : WalletState × TwoPhaseOutcome :=
  let (s₁, cOut) := commitCounter s req
  (s₁, match cOut with
    | .committed idx =>
        match computeSig s₁ req idx with
        | some sig => .signed idx sig
        | none => .abortedNoSig
    | .rejectedNotProvisioned => .rejectedNotProvisioned
    | .rejectedUserDeclined => .rejectedUserDeclined
    | .rejectedBudgetExhausted => .rejectedBudgetExhausted
    | .faultBeforeCommit => .abortedNoSig)

def TwoPhaseCounterSpec
    (p : Params)
    (commitCounter : WalletState → SignRequest → WalletState × CommitOutcome)
    (computeSig : WalletState → SignRequest → Nat → Option ByteArray) : Prop :=
  (∀ s req,
    let (s₁, cOut) := commitCounter s req
    s₁.provisioned = s.provisioned ∧ s₁.publicKey = s.publicKey ∧
    match cOut with
    | .committed idx =>
        s.provisioned = true ∧ req.userConfirmedButton = true ∧
        s.sigCounter < p.maxSignatureBudget ∧ idx = s.sigCounter ∧
        s₁.sigCounter = s.sigCounter + 1
    | .rejectedNotProvisioned => s.provisioned = false ∧ s₁.sigCounter = s.sigCounter
    | .rejectedUserDeclined =>
        s.provisioned = true ∧ req.userConfirmedButton = false ∧ s₁.sigCounter = s.sigCounter
    | .rejectedBudgetExhausted =>
        s.provisioned = true ∧ req.userConfirmedButton = true ∧
        p.maxSignatureBudget ≤ s.sigCounter ∧ s₁.sigCounter = s.sigCounter
    | .faultBeforeCommit => s₁.sigCounter = s.sigCounter) ∧
  (∀ s₁ req idx sig, computeSig s₁ req idx = some sig → sig.size = p.sigBytes)

private theorem runTwoPhase_signed_step
    {p : Params} {commitCounter : WalletState → SignRequest → WalletState × CommitOutcome}
    {computeSig : WalletState → SignRequest → Nat → Option ByteArray}
    (hSpec : TwoPhaseCounterSpec p commitCounter computeSig)
    {s : WalletState} {req : SignRequest} {idx : Nat} {sig : ByteArray}
    (hSig : (runTwoPhase commitCounter computeSig s req).2 = .signed idx sig) :
    idx = s.sigCounter ∧ (commitCounter s req).1.sigCounter = s.sigCounter + 1 := by
  rcases hSpec.1 s req with ⟨_, _, hOut⟩
  dsimp only [runTwoPhase] at hSig
  cases hC : (commitCounter s req).2 <;> simp only [hC, reduceCtorEq] at hOut hSig
  rename_i r
  cases hComp : computeSig (commitCounter s req).1 req r <;>
    simp only [hComp, reduceCtorEq, TwoPhaseOutcome.signed.injEq] at hSig
  rcases hOut with ⟨_, _, _, _, _⟩
  exact ⟨by omega, by omega⟩

theorem twoPhase_no_counter_reuse
    (p : Params) (commitCounter : WalletState → SignRequest → WalletState × CommitOutcome)
    (computeSig₁ computeSig₂ : WalletState → SignRequest → Nat → Option ByteArray)
    (hSpec₁ : TwoPhaseCounterSpec p commitCounter computeSig₁)
    (hSpec₂ : TwoPhaseCounterSpec p commitCounter computeSig₂)
    (s₀ : WalletState) (req₁ req₂ : SignRequest) :
    let (s₁, out₁) := runTwoPhase commitCounter computeSig₁ s₀ req₁
    let (_, out₂) := runTwoPhase commitCounter computeSig₂ s₁ req₂
    ((commitCounter s₀ req₁).2 = .faultBeforeCommit →
      out₁ = .abortedNoSig ∧ s₁.sigCounter = s₀.sigCounter) ∧
    (∀ idx₁ sig₁ idx₂ sig₂,
      out₁ = .signed idx₁ sig₁ → out₂ = .signed idx₂ sig₂ → idx₁ < idx₂) ∧
    (∀ idx₁ idx₂ sig₂,
      (commitCounter s₀ req₁).2 = .committed idx₁ →
      out₁ = .abortedNoSig → out₂ = .signed idx₂ sig₂ → idx₁ < idx₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hF
    rcases hSpec₁.1 s₀ req₁ with ⟨_, _, hOut₁⟩
    rw [hF] at hOut₁ ⊢
    exact ⟨rfl, hOut₁⟩
  · intro idx₁ sig₁ idx₂ sig₂ hS₁ hS₂
    have ⟨_, _⟩ := runTwoPhase_signed_step hSpec₁ hS₁
    have ⟨_, _⟩ := runTwoPhase_signed_step hSpec₂ hS₂
    omega
  · intro idx₁ idx₂ sig₂ hComm₁ _ hS₂
    rcases hSpec₁.1 s₀ req₁ with ⟨_, _, hOut₁⟩
    simp only [hComm₁] at hOut₁
    have ⟨_, _⟩ := runTwoPhase_signed_step hSpec₂ hS₂
    omega

/-! ## 5. Transaction Intent, Display Non-Ambiguity & Explicit USB `extractInTcb` Gate -/

structure TxIntent where
  chainId : Nat
  account : List UInt8
  target : List UInt8
  valueWei : Nat
  dataHash : List UInt8
  nonce : Nat
  maxFee : Nat
  deriving DecidableEq, Repr

def TxIntentAdmitted (tx : TxIntent) : Prop :=
  tx.chainId < 2 ^ 64 ∧ tx.account.length = 20 ∧ tx.target.length = 20 ∧
  tx.valueWei < 2 ^ 256 ∧ tx.dataHash.length = 32 ∧
  tx.nonce < 2 ^ 64 ∧ tx.maxFee < 2 ^ 128

def DisplayNonAmbiguousOn
    {Tx Summary Digest : Type}
    (admitted : Tx → Prop) (txDigest : Tx → Digest) (renderDisplay : Tx → Summary) : Prop :=
  ∀ tx₁ tx₂, admitted tx₁ → admitted tx₂ →
    txDigest tx₁ ≠ txDigest tx₂ → renderDisplay tx₁ ≠ renderDisplay tx₂

inductive RawStepOutcome where
  | routed (out : SignOutcome)
  | rejectedMalformedFrame
  deriving DecidableEq

def RoutingGateSpec
    (p : Params) (extractInTcb : ByteArray → Option SignRequest)
    (signStep : WalletState → SignRequest → WalletState × SignOutcome)
    (rawStep : WalletState → ByteArray → WalletState × RawStepOutcome) : Prop :=
  WalletStepSpec p signStep ∧
  ∀ (s : WalletState) (raw : ByteArray),
    match extractInTcb raw with
    | none => rawStep s raw = (s, .rejectedMalformedFrame)
    | some req => let (s', out) := signStep s req; rawStep s raw = (s', .routed out)

theorem routingGate_counter_monotone_and_bounded
    (p : Params) (extractInTcb : ByteArray → Option SignRequest)
    (signStep : WalletState → SignRequest → WalletState × SignOutcome)
    (rawStep : WalletState → ByteArray → WalletState × RawStepOutcome)
    (hGate : RoutingGateSpec p extractInTcb signStep rawStep)
    (s : WalletState) (raw : ByteArray) (hBounded : s.sigCounter ≤ p.maxSignatureBudget) :
    let (s', _) := rawStep s raw
    s.sigCounter ≤ s'.sigCounter ∧ s'.sigCounter ≤ p.maxSignatureBudget := by
  rcases hGate with ⟨hStep, hRoute⟩
  have hR := hRoute s raw
  cases hExt : extractInTcb raw <;> simp only [hExt] at hR
  · rw [hR]
    exact ⟨Nat.le_refl _, hBounded⟩
  · rename_i req
    rw [hR]
    exact counter_monotone_and_bounded p signStep hStep s req hBounded

/-! ## 6. SCE `combohash` (`hashcore.sv` `HT_SHA3`, `d32 == 0`) Asymmetric 64-Bit Lane Mapping -/

def ComboHashLaneSpec
    (packMsgLane : Bool → UInt64 → UInt32 × UInt32)
    (unpackHoutLane : Bool → UInt32 → UInt32 → UInt64) : Prop :=
  (∀ (opt3MsgSwap : Bool) (lane : UInt64),
    let hi32 : UInt32 := (lane >>> 32).toUInt32
    let lo32 : UInt32 := lane.toUInt32
    packMsgLane opt3MsgSwap lane = if opt3MsgSwap then (hi32, lo32) else (lo32, hi32)) ∧
  (∀ (opt3HoutSwap : Bool) (wEven wOdd : UInt32),
    unpackHoutLane opt3HoutSwap wEven wOdd =
      if opt3HoutSwap then (wOdd.toUInt64 <<< 32) ||| wEven.toUInt64
      else (wEven.toUInt64 <<< 32) ||| wOdd.toUInt64)

end LeanKey.Spec
