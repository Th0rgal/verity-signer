/-
  Tests.Mutants: Non-vacuity `okWitness` proofs and bilateral `M1..M5` mutant refutations.
-/

import Spec

namespace LeanKey.Tests.Mutants

open LeanKey
open LeanKey.Spec

/-! ## Part 1: Concrete Reference Implementations & Satisfiability Witnesses (`okWitness`) -/

def refForsAddr (leafIdx k l j : Nat) : List UInt8 :=
  encodeAddress16 8 0 (forsPos k l j) leafIdx

theorem okWitness_ForsAddressSpec : ForsAddressSpec refForsAddr := by
  refine ⟨fun _ _ _ _ _ => ⟨rfl, rfl⟩, ?_⟩
  intro leafIdx₁ k₁ l₁ j₁ leafIdx₂ k₂ l₂ j₂ h₁ h₂ hEq
  exact forsAddress_injective h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2 h₂.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2 hEq

def sampleQuery0 : HashDomain :=
  { pkSeed := List.replicate 16 1, adrs16 := refForsAddr 0 0 0 0, payload := List.replicate 32 2 }

def sampleQuery1 : HashDomain :=
  { pkSeed := List.replicate 16 1, adrs16 := refForsAddr 1 0 0 0, payload := List.replicate 32 2 }

theorem okWitness_CollisionFreeOn :
    sampleQuery0 ≠ sampleQuery1 ∧
    CollisionFreeOn (fun q : HashDomain => q.adrs16) [sampleQuery0, sampleQuery1] := by
  refine ⟨by decide, ?_⟩
  intro x hx y hy hEq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exfalso
    revert hEq
    decide
  · exfalso
    revert hEq
    decide
  · rfl

theorem okWitness_wotsDigitsValid :
    wotsDigitsValid Params.leanSphincsS_Light (List.replicate 64 2) := by
  refine ⟨by decide, ?_, by decide⟩
  intro d hd
  rw [List.mem_replicate] at hd
  rcases hd with ⟨_, rfl⟩
  decide

def refWotsCheck (p : Params) (digits : List Nat) : Bool :=
  decide (digits.length = p.l) && digits.all (fun d => decide (d < p.w)) && decide (digits.sum = p.swn)

theorem okWitness_WotsCheckSpec (p : Params) : WotsCheckSpec p (refWotsCheck p) := by
  intro digits
  simp only [refWotsCheck, wotsDigitsValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
             and_assoc]

def dummySigBytes (p : Params) : ByteArray :=
  ByteArray.mk (Array.replicate p.sigBytes 0)

private theorem dummySigBytes_size (p : Params) : (dummySigBytes p).size = p.sigBytes := by
  simp [dummySigBytes, ByteArray.size]

def refSignStep (p : Params) (s : WalletState) (req : SignRequest) : WalletState × SignOutcome :=
  if !s.provisioned then
    (s, .rejectedNotProvisioned)
  else if !req.userConfirmedButton then
    (s, .rejectedUserDeclined)
  else if s.sigCounter < p.maxSignatureBudget then
    ({ s with sigCounter := s.sigCounter + 1 }, .signed (dummySigBytes p))
  else
    (s, .rejectedBudgetExhausted)

theorem okWitness_WalletStepSpec (p : Params) : WalletStepSpec p (refSignStep p) := by
  intro ⟨prov, ctr, pk⟩ ⟨payload, btn⟩
  unfold refSignStep
  cases prov <;> cases btn
  · simp
  · simp
  · simp
  · by_cases hLt : ctr < p.maxSignatureBudget
    · simp [hLt, dummySigBytes_size]
    · have hGe : p.maxSignatureBudget ≤ ctr := by omega
      simp [hLt, hGe]

theorem okWitness_WalletStep_reachable :
    let s₀ : WalletState := { provisioned := true, sigCounter := 0, publicKey := ByteArray.empty }
    let req : SignRequest := { txPayload := ByteArray.empty, userConfirmedButton := true }
    let (s₁, out) := refSignStep Params.leanSphincsS_Light s₀ req
    s₁.sigCounter = 1 ∧ out = .signed (dummySigBytes Params.leanSphincsS_Light) :=
  ⟨rfl, rfl⟩

def refCommitCounter (p : Params) (faultPre : Bool) (s : WalletState) (req : SignRequest) :
    WalletState × CommitOutcome :=
  if faultPre then (s, .faultBeforeCommit)
  else if !s.provisioned then (s, .rejectedNotProvisioned)
  else if !req.userConfirmedButton then (s, .rejectedUserDeclined)
  else if s.sigCounter < p.maxSignatureBudget then
    ({ s with sigCounter := s.sigCounter + 1 }, .committed s.sigCounter)
  else (s, .rejectedBudgetExhausted)

def refComputeSig (p : Params) (faultPost : Bool) (_ : WalletState) (_ : SignRequest) (_ : Nat) :
    Option ByteArray :=
  if faultPost then none else some (dummySigBytes p)

theorem okWitness_TwoPhaseCounterSpec (p : Params) (faultPre faultPost : Bool) :
    TwoPhaseCounterSpec p (refCommitCounter p faultPre) (refComputeSig p faultPost) := by
  refine ⟨?_, ?_⟩
  · intro ⟨prov, ctr, pk⟩ ⟨payload, btn⟩
    unfold refCommitCounter
    cases faultPre
    · cases prov <;> cases btn
      · simp
      · simp
      · simp
      · by_cases hLt : ctr < p.maxSignatureBudget
        · simp [hLt]
        · have hGe : p.maxSignatureBudget ≤ ctr := by omega
          simp [hLt, hGe]
    · simp
  · intro _ _ _ sig hSome
    unfold refComputeSig at hSome
    cases faultPost <;> simp only [ite_false, ite_true, reduceCtorEq, Option.some.injEq] at hSome
    rw [← hSome]
    exact dummySigBytes_size p

abbrev DisplaySummary := Nat × List UInt8 × List UInt8 × Nat × List UInt8 × Nat × Nat

def refTxDigest (tx : TxIntent) : DisplaySummary :=
  (tx.chainId, tx.account, tx.target, tx.valueWei, tx.dataHash, tx.nonce, tx.maxFee)

def refRenderDisplay (tx : TxIntent) : DisplaySummary :=
  (tx.chainId, tx.account, tx.target, tx.valueWei, tx.dataHash, tx.nonce, tx.maxFee)

def sampleTxMainnet : TxIntent := {
  chainId := 1, account := List.replicate 20 0x11, target := List.replicate 20 0x22,
  valueWei := 1000000000000000000, dataHash := List.replicate 32 0xaa,
  nonce := 7, maxFee := 21000000000
}

def sampleTxSepolia : TxIntent := { sampleTxMainnet with chainId := 11155111 }
def sampleTxAltCalldata : TxIntent := { sampleTxMainnet with dataHash := List.replicate 32 0xbb }

theorem okWitness_DisplayNonAmbiguousOn :
    TxIntentAdmitted sampleTxMainnet ∧
    DisplayNonAmbiguousOn TxIntentAdmitted refTxDigest refRenderDisplay := by
  refine ⟨by unfold TxIntentAdmitted sampleTxMainnet; decide, ?_⟩
  intro _ _ _ _ hNeq
  exact hNeq

def refExtractInTcb (raw : ByteArray) : Option SignRequest :=
  if 2 ≤ raw.size then
    some { userConfirmedButton := decide ((raw.get! 0).toNat = 1), txPayload := raw.extract 1 raw.size }
  else none

def refRawStep (p : Params) (s : WalletState) (raw : ByteArray) : WalletState × RawStepOutcome :=
  match refExtractInTcb raw with
  | none => (s, .rejectedMalformedFrame)
  | some req => let (s', out) := refSignStep p s req; (s', .routed out)

theorem okWitness_RoutingGateSpec (p : Params) :
    RoutingGateSpec p refExtractInTcb (refSignStep p) (refRawStep p) := by
  refine ⟨okWitness_WalletStepSpec p, ?_⟩
  intro s raw
  unfold refRawStep
  cases refExtractInTcb raw <;> rfl

def refPackMsgLane (opt3MsgSwap : Bool) (lane : UInt64) : UInt32 × UInt32 :=
  let hi32 := (lane >>> 32).toUInt32
  let lo32 := lane.toUInt32
  if opt3MsgSwap then (hi32, lo32) else (lo32, hi32)

def refUnpackHoutLane (opt3HoutSwap : Bool) (wEven wOdd : UInt32) : UInt64 :=
  if opt3HoutSwap then (wOdd.toUInt64 <<< 32) ||| wEven.toUInt64
  else (wEven.toUInt64 <<< 32) ||| wOdd.toUInt64

theorem okWitness_ComboHashLaneSpec : ComboHashLaneSpec refPackMsgLane refUnpackHoutLane :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem okWitness_ComboHashLane_roundtrip (lane : UInt64) :
    let (mEven, mOdd) := refPackMsgLane false lane
    refUnpackHoutLane false mOdd mEven = lane := by
  change (((lane >>> 32).toUInt32.toUInt64 <<< 32) ||| lane.toUInt32.toUInt64) = lane
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have hlt : lane.toNat < 18446744073709551616 := lane.toNat_lt
  have h32 : UInt64.toNat 32 = 32 := rfl
  simp only [UInt64.toNat_toBitVec, UInt64.toNat_or, UInt64.toNat_shiftLeft,
             UInt64.toNat_shiftRight, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32,
             Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, h32, Nat.reduceMod, Nat.reducePow]
  have hSimpl : lane.toNat / 4294967296 % 4294967296 * 4294967296 % 18446744073709551616 =
                2 ^ 32 * (lane.toNat / 2 ^ 32) := by omega
  rw [hSimpl]
  have hMod : lane.toNat % 4294967296 = lane.toNat % 2 ^ 32 := rfl
  rw [hMod]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow_mul, Nat.testBit_mod_two_pow]
  rcases Nat.lt_or_ge i 32 with hi | hi
  · have hnot : ¬(32 ≤ i) := by omega
    simp [hi, hnot]
  · have hnot : ¬(i < 32) := by omega
    simp only [hi, hnot, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.or_false]
    change (lane.toNat / 2 ^ 32).testBit (i - 32) = lane.toNat.testBit i
    rw [Nat.testBit_div_two_pow]
    congr 1
    omega

/-! ## Part 2: Kernel-Checked Refutations (`¬ Spec M_i`) on Realistic Bug Mutants `M1..M5` -/

/-- `M1` (`nconsigny/SPHINCS-` B-01): drops `leafIdx` (`lo := 0`) in FORS `FTS_PRF` address. -/
def mutantM1_forsDropLeafIdx (_leafIdx k l j : Nat) : List UInt8 :=
  encodeAddress16 8 0 (forsPos k l j) 0

theorem refute_M1_forsDropLeafIdx : ¬ ForsAddressSpec mutantM1_forsDropLeafIdx := by
  intro hSpec
  have hB₀ : ForsTupleBounded 0 0 0 0 := by unfold ForsTupleBounded; decide
  have hB₁ : ForsTupleBounded 1 0 0 0 := by unfold ForsTupleBounded; decide
  have hInj := hSpec.2 0 0 0 0 1 0 0 0 hB₀ hB₁ rfl
  omega

/-- `M2a` (WOTS+C range bypass): checks length and sum `swn` without per-digit `< w` bound. -/
def mutantM2a_wotsRangeBypass (p : Params) (digits : List Nat) : Bool :=
  decide (digits.length = p.l) && decide (digits.sum = p.swn)

theorem refute_M2a_wotsRangeBypass :
    ¬ WotsCheckSpec Params.leanSphincsS_Light
        (mutantM2a_wotsRangeBypass Params.leanSphincsS_Light) := by
  intro hSpec
  let bad := 128 :: List.replicate 63 0
  have hOk : mutantM2a_wotsRangeBypass Params.leanSphincsS_Light bad = true := by decide
  have hValid := (hSpec bad).mp hOk
  have hLt := hValid.2.1 128 (by simp [bad])
  have hw : Params.leanSphincsS_Light.w = 4 := rfl
  omega

/-- `M2b` (WOTS+C sum bypass): checks length and `< w` range without enforcing `digits.sum = swn`. -/
def mutantM2b_wotsSumBypass (p : Params) (digits : List Nat) : Bool :=
  decide (digits.length = p.l) && digits.all (fun d => decide (d < p.w))

theorem refute_M2b_wotsSumBypass :
    ¬ WotsCheckSpec Params.leanSphincsS_Light
        (mutantM2b_wotsSumBypass Params.leanSphincsS_Light) := by
  intro hSpec
  let bad := List.replicate 64 0
  have hOk : mutantM2b_wotsSumBypass Params.leanSphincsS_Light bad = true := by decide
  have hValid := (hSpec bad).mp hOk
  have hSum : bad.sum = 0 := by decide
  have hSwn : Params.leanSphincsS_Light.swn = 128 := rfl
  have hEq := hValid.2.2
  omega

/-- `M3a` (Wallet step without counter advance): emits `.signed` while leaving `sigCounter` unchanged. -/
def mutantM3a_noCounterAdvance (p : Params) (s : WalletState) (req : SignRequest) :
    WalletState × SignOutcome :=
  if !s.provisioned then (s, .rejectedNotProvisioned)
  else if !req.userConfirmedButton then (s, .rejectedUserDeclined)
  else if s.sigCounter < p.maxSignatureBudget then (s, .signed (dummySigBytes p))
  else (s, .rejectedBudgetExhausted)

theorem refute_M3a_noCounterAdvance :
    ¬ WalletStepSpec Params.leanSphincsS_Light
        (mutantM3a_noCounterAdvance Params.leanSphincsS_Light) := by
  intro hSpec
  let s₀ : WalletState := { provisioned := true, sigCounter := 0, publicKey := ByteArray.empty }
  let req : SignRequest := { txPayload := ByteArray.empty, userConfirmedButton := true }
  rcases hSpec s₀ req with ⟨_, _, hOut⟩
  dsimp only [mutantM3a_noCounterAdvance, s₀, req, Params.leanSphincsS_Light] at hOut
  simp only [Nat.zero_lt_succ] at hOut
  omega

/-- `M3b` (Wallet step over-budget off-by-one): allows signing when `sigCounter == maxSignatureBudget`. -/
def mutantM3b_overBudget (p : Params) (s : WalletState) (req : SignRequest) :
    WalletState × SignOutcome :=
  if !s.provisioned then (s, .rejectedNotProvisioned)
  else if !req.userConfirmedButton then (s, .rejectedUserDeclined)
  else if s.sigCounter ≤ p.maxSignatureBudget then
    ({ s with sigCounter := s.sigCounter + 1 }, .signed (dummySigBytes p))
  else (s, .rejectedBudgetExhausted)

theorem refute_M3b_overBudget :
    ¬ WalletStepSpec Params.leanSphincsS_Light
        (mutantM3b_overBudget Params.leanSphincsS_Light) := by
  intro hSpec
  let sCap : WalletState :=
    { provisioned := true, sigCounter := 20000, publicKey := ByteArray.empty }
  let req : SignRequest := { txPayload := ByteArray.empty, userConfirmedButton := true }
  rcases hSpec sCap req with ⟨_, _, hOut⟩
  dsimp only [mutantM3b_overBudget, sCap, req, Params.leanSphincsS_Light] at hOut
  omega

/-- `M4a` (Display renderer dropping `chainId`): allows cross-chain replay ambiguity. -/
def mutantM4a_dropChainId (tx : TxIntent) : DisplaySummary :=
  (0, tx.account, tx.target, tx.valueWei, tx.dataHash, tx.nonce, tx.maxFee)

theorem refute_M4a_dropChainId :
    ¬ DisplayNonAmbiguousOn TxIntentAdmitted refTxDigest mutantM4a_dropChainId := by
  intro hSpec
  have hAdm₁ : TxIntentAdmitted sampleTxMainnet := by unfold TxIntentAdmitted sampleTxMainnet; decide
  have hAdm₂ : TxIntentAdmitted sampleTxSepolia := by
    unfold TxIntentAdmitted sampleTxSepolia sampleTxMainnet; decide
  have hDiff : refTxDigest sampleTxMainnet ≠ refTxDigest sampleTxSepolia := by decide
  exact hSpec sampleTxMainnet sampleTxSepolia hAdm₁ hAdm₂ hDiff rfl

/-- `M4b` (Display renderer dropping `dataHash`): allows blind calldata substitution. -/
def mutantM4b_dropDataHash (tx : TxIntent) : DisplaySummary :=
  (tx.chainId, tx.account, tx.target, tx.valueWei, [], tx.nonce, tx.maxFee)

theorem refute_M4b_dropDataHash :
    ¬ DisplayNonAmbiguousOn TxIntentAdmitted refTxDigest mutantM4b_dropDataHash := by
  intro hSpec
  have hAdm₁ : TxIntentAdmitted sampleTxMainnet := by unfold TxIntentAdmitted sampleTxMainnet; decide
  have hAdm₂ : TxIntentAdmitted sampleTxAltCalldata := by
    unfold TxIntentAdmitted sampleTxAltCalldata sampleTxMainnet; decide
  have hDiff : refTxDigest sampleTxMainnet ≠ refTxDigest sampleTxAltCalldata := by decide
  exact hSpec sampleTxMainnet sampleTxAltCalldata hAdm₁ hAdm₂ hDiff rfl

/-- `M5` (SCE `combohash` symmetric LE bug): assumes `SEG_HOUT` (`opt3 = 0`) places `lo32` in `wEven`
    and `hi32` in `wOdd`, violating `hashcore.sv:183` (`~d64tog ? ramwdat[63:32] : ramwdat[31:0]`). -/
def mutantM5_unpackSymmetricLE (opt3HoutSwap : Bool) (wEven wOdd : UInt32) : UInt64 :=
  if opt3HoutSwap then (wEven.toUInt64 <<< 32) ||| wOdd.toUInt64
  else (wOdd.toUInt64 <<< 32) ||| wEven.toUInt64

theorem refute_M5_comboHashSymmetricLE :
    ¬ ComboHashLaneSpec refPackMsgLane mutantM5_unpackSymmetricLE := by
  intro hSpec
  have hEq := hSpec.2 false 0xF1258F79 0x40E1DDE7
  revert hEq
  decide

end LeanKey.Tests.Mutants
