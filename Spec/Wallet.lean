/-
  Spec.Wallet: the wallet's state machine around the signer.

  The wallet owns the lifetime budget of the key. It reserves the next counter value durably before
  the signer runs and commits it after the signature is out. A reset between the two phases
  consumes the reservation: the budget never goes back.
-/

import Spec

namespace LeanKey.Spec

open LeanKey

/-! ### The state, the requests, the answers -/

/-- The durable state of the wallet. -/
structure Wallet where
  /-- Whether a key is provisioned. -/
  provisioned : Bool
  /-- The profile fixed at provisioning: the pruning exponent and the lifetime limit. -/
  profile : Profile
  /-- Signatures committed. -/
  used : Nat
  /-- Reservations made and not committed: one in flight, or lost to a reset. -/
  reserved : Nat
  deriving DecidableEq

/-- The budget consumed so far. -/
def Wallet.budget (w : Wallet) : Nat := w.used + w.reserved

/-- A signing request: the bytes to sign and the user's answer to the confirmation prompt. -/
structure Request where
  message : Bytes
  confirmed : Bool
  deriving DecidableEq

/-- What the wallet answers. -/
inductive Outcome where
  | signed (counter : Nat) (sig : Bytes)
  | rejectedNotProvisioned
  | rejectedUserDeclined
  | rejectedBudgetExhausted
  | rejectedBadMessage
  | rejectedNoSignature
  deriving DecidableEq

/-- The answer of the first phase. -/
inductive Reservation where
  | reserved (counter : Nat)
  | rejectedNotProvisioned
  | rejectedBadMessage
  | rejectedUserDeclined
  | rejectedBudgetExhausted
  deriving DecidableEq

/-! ### The two phases -/

/-- Phase one, durable: check the request and reserve the next counter value, or refuse. -/
def reserve (w : Wallet) (req : Request) : Wallet × Reservation :=
  if ¬ w.provisioned then (w, .rejectedNotProvisioned)
  else if req.message.length ≠ MSG_LEN then (w, .rejectedBadMessage)
  else if ¬ req.confirmed then (w, .rejectedUserDeclined)
  else if w.profile.limit ≤ w.budget then (w, .rejectedBudgetExhausted)
  else ({ w with reserved := w.reserved + 1 }, .reserved (w.budget + 1))

/-- Phase two: commit the reservation when the signer answers, keep it consumed when it does not. -/
def commit (w : Wallet) (counter : Nat) (sig : Option Bytes) : Wallet × Outcome :=
  match sig with
  | some s => ({ w with used := w.used + 1, reserved := w.reserved - 1 }, .signed counter s)
  | none => (w, .rejectedNoSignature)

/-- One request: reserve, sign under the reservation, commit. -/
def walletStep (w : Wallet) (req : Request) (signer : Nat → Bytes → Option Bytes) :
    Wallet × Outcome :=
  match reserve w req with
  | (w₁, .reserved counter) => commit w₁ counter (signer counter req.message)
  | (w₁, .rejectedNotProvisioned) => (w₁, .rejectedNotProvisioned)
  | (w₁, .rejectedBadMessage) => (w₁, .rejectedBadMessage)
  | (w₁, .rejectedUserDeclined) => (w₁, .rejectedUserDeclined)
  | (w₁, .rejectedBudgetExhausted) => (w₁, .rejectedBudgetExhausted)

/-! ### The obligations of one step -/

/-- Every refusal leaves the state untouched. A signature comes out only for a provisioned wallet,
    a confirmed request of the right length and a budget that is not exhausted, and it carries the
    next counter value of the budget. -/
def WalletStepSpec
    (step : Wallet → Request → (Nat → Bytes → Option Bytes) → Wallet × Outcome) : Prop :=
  ∀ (signer : Nat → Bytes → Option Bytes) (w : Wallet) (req : Request),
    w.budget ≤ w.profile.limit →
    let (w', out) := step w req signer
    w'.profile = w.profile ∧ w'.provisioned = w.provisioned ∧
    w.budget ≤ w'.budget ∧ w'.budget ≤ w'.profile.limit ∧
    (∀ counter sig, out = .signed counter sig →
      w.provisioned = true ∧ req.confirmed = true ∧ req.message.length = MSG_LEN ∧
      counter = w.budget + 1 ∧ counter ≤ w'.budget ∧ w'.used = w.used + 1 ∧
      signer counter req.message = some sig) ∧
    (out = .rejectedNotProvisioned → w.provisioned = false ∧ w' = w) ∧
    (out = .rejectedBadMessage → w.provisioned = true ∧ req.message.length ≠ MSG_LEN ∧ w' = w) ∧
    (out = .rejectedUserDeclined → w.provisioned = true ∧ req.confirmed = false ∧ w' = w) ∧
    (out = .rejectedBudgetExhausted →
      w.provisioned = true ∧ req.confirmed = true ∧ req.message.length = MSG_LEN ∧
      w.profile.limit ≤ w.budget ∧ w' = w) ∧
    (out = .rejectedNoSignature →
      w.provisioned = true ∧ req.confirmed = true ∧ req.message.length = MSG_LEN ∧
      signer (w.budget + 1) req.message = none ∧ w'.reserved = w.reserved + 1 ∧ w'.used = w.used)

theorem walletStep_spec : WalletStepSpec walletStep := by
  intro signer w req hb
  by_cases hp : w.provisioned
  · by_cases hm : req.message.length = MSG_LEN
    · by_cases hc : req.confirmed
      · by_cases hl : w.profile.limit ≤ w.budget
        · simp [walletStep, reserve, hp, hm, hc, hl,
            -Nat.left_eq_add, -Nat.add_eq_left, -Nat.right_eq_add] <;> omega
        · simp [walletStep, reserve, commit, hp, hm, hc, hl,
            -Nat.left_eq_add, -Nat.add_eq_left, -Nat.right_eq_add]
          cases hs : signer (w.budget + 1) req.message with
          | none =>
            simp [Wallet.budget, -Nat.left_eq_add, -Nat.add_eq_left, -Nat.right_eq_add] at hl ⊢ <;> omega
          | some s =>
            simp [Wallet.budget, -Nat.left_eq_add, -Nat.add_eq_left, -Nat.right_eq_add] at hl ⊢
            refine ⟨by omega, by omega, ?_⟩
            exact hs
      · simp [walletStep, reserve, hp, hm, hc,
          -Nat.left_eq_add, -Nat.add_eq_left, -Nat.right_eq_add] <;> omega
    · simp [walletStep, reserve, hp, hm,
        -Nat.left_eq_add, -Nat.add_eq_left, -Nat.right_eq_add] <;> omega
  · simp [walletStep, reserve, hp,
      -Nat.left_eq_add, -Nat.add_eq_left, -Nat.right_eq_add] <;> omega

/-! ### Runs: the budget is monotone and no counter value is used twice -/

/-- A run of the wallet over a list of requests. -/
def run (signer : Nat → Bytes → Option Bytes) : Wallet → List Request → Wallet × List Outcome
  | w, [] => (w, [])
  | w, req :: reqs =>
      let (w₁, out) := walletStep w req signer
      let (w₂, outs) := run signer w₁ reqs
      (w₂, out :: outs)

/-- Two outcomes are ordered when two signatures carry increasing counter values. -/
def CounterOrder (o₁ o₂ : Outcome) : Prop :=
  ∀ c₁ s₁ c₂ s₂, o₁ = .signed c₁ s₁ → o₂ = .signed c₂ s₂ → c₁ < c₂

/-- Over a run that starts inside the budget: the profile and the key do not change, the budget
    never decreases and never passes the limit, every signature carries a counter value above the
    starting budget and inside the final one, and the counter values of the run increase. -/
theorem run_counters_increasing (signer : Nat → Bytes → Option Bytes) :
    ∀ (reqs : List Request) (w : Wallet), w.budget ≤ w.profile.limit →
      let (w', outs) := run signer w reqs
      w'.profile = w.profile ∧ w'.provisioned = w.provisioned ∧
      w.budget ≤ w'.budget ∧ w'.budget ≤ w'.profile.limit ∧
      (∀ out ∈ outs, ∀ c s, out = .signed c s → w.budget < c ∧ c ≤ w'.budget) ∧
      List.Pairwise CounterOrder outs
  | [], w, hb => by simp [run, hb, -Nat.left_eq_add, -Nat.add_eq_left, -Nat.right_eq_add] <;> omega
  | req :: reqs, w, hb => by
      have hs := walletStep_spec signer w req hb
      cases hstep : walletStep w req signer with
      | mk w₁ out =>
        simp only [hstep] at hs
        have ih := run_counters_increasing signer reqs w₁ hs.2.2.2.1
        cases hrun : run signer w₁ reqs with
        | mk w₂ outs =>
          simp only [hrun] at ih
          simp only [run, hstep, hrun]
          rcases hs with ⟨hprof, hprov, hmono, hbound, hsigned, _, _, _, _, _⟩
          rcases ih with ⟨hprof', hprov', hmono', hbound', hmem', hpair'⟩
          refine ⟨by rw [hprof', hprof], by rw [hprov', hprov], by omega, hbound', ?_, ?_⟩
          · intro o ho c s hcs
            rcases List.mem_cons.mp ho with rfl | ho'
            · have h := hsigned c s hcs
              exact ⟨by omega, by omega⟩
            · have h := hmem' o ho' c s hcs
              exact ⟨by omega, by omega⟩
          · rw [List.pairwise_cons]
            refine ⟨?_, hpair'⟩
            intro o' ho' c₁ s₁ c₂ s₂ h₁ h₂
            have h := hsigned c₁ s₁ h₁
            have h' := hmem' o' ho' c₂ s₂ h₂
            omega

/-- Two requests in a row never share a counter value: not when the first one signed, not when it
    reserved and lost its signature, and a refusal consumes nothing at all. -/
theorem twoPhase_no_counter_reuse (signer : Nat → Bytes → Option Bytes)
    (w : Wallet) (req₁ req₂ : Request) (hb : w.budget ≤ w.profile.limit) :
    let (w₁, out₁) := walletStep w req₁ signer
    let (_, out₂) := walletStep w₁ req₂ signer
    (∀ c₁ s₁ c₂ s₂, out₁ = .signed c₁ s₁ → out₂ = .signed c₂ s₂ → c₁ < c₂) ∧
    (out₁ = .rejectedNoSignature → ∀ c₂ s₂, out₂ = .signed c₂ s₂ → w.budget + 1 < c₂) ∧
    (∀ r, out₁ = r →
      (r = .rejectedNotProvisioned ∨ r = .rejectedBadMessage ∨ r = .rejectedUserDeclined ∨
        r = .rejectedBudgetExhausted) →
      ∀ c₂ s₂, out₂ = .signed c₂ s₂ → c₂ = w.budget + 1) := by
  have hs₁ := walletStep_spec signer w req₁ hb
  cases h₁ : walletStep w req₁ signer with
  | mk w₁ out₁ =>
    simp only [h₁] at hs₁
    have hs₂ := walletStep_spec signer w₁ req₂ hs₁.2.2.2.1
    cases h₂ : walletStep w₁ req₂ signer with
    | mk w₂ out₂ =>
      simp only [h₂] at hs₂
      simp only [h₂]
      rcases hs₁ with ⟨_, _, hmono, _, hsigned, hnp, hbm, hud, hbe, hns⟩
      rcases hs₂ with ⟨_, _, _, _, hsigned₂, _, _, _, _, _⟩
      refine ⟨?_, ?_, ?_⟩
      · intro c₁ s₁ c₂ s₂ e₁ e₂
        have h := hsigned c₁ s₁ e₁
        have h' := hsigned₂ c₂ s₂ e₂
        simp only [Wallet.budget] at h h'
        omega
      · intro e₁ c₂ s₂ e₂
        have h := hns e₁
        have h' := hsigned₂ c₂ s₂ e₂
        simp only [Wallet.budget] at h h' ⊢
        omega
      · intro r e₁ hr c₂ s₂ e₂
        have h' := hsigned₂ c₂ s₂ e₂
        have hw : w₁ = w := by
          rcases hr with rfl | rfl | rfl | rfl
          · exact (hnp e₁).2
          · exact (hbm e₁).2.2
          · exact (hud e₁).2.2
          · exact (hbe e₁).2.2.2.2
        rw [hw] at h'
        omega

/-! ### The routing gate: a frame is either parsed or refused, and nothing else reaches the wallet -/

/-- `extract` is the parser of the wire format and belongs to the trusted base. A frame it
    refuses leaves the wallet untouched; a frame it accepts is routed to exactly one step. -/
def RoutingGateSpec (extract : Bytes → Option Request)
    (rawStep : Wallet → Bytes → (Nat → Bytes → Option Bytes) → Wallet × Outcome) : Prop :=
  ∀ signer w raw,
    match extract raw with
    | none => rawStep w raw signer = (w, .rejectedBadMessage)
    | some req => rawStep w raw signer = walletStep w req signer

def rawStep (extract : Bytes → Option Request) (w : Wallet) (raw : Bytes)
    (signer : Nat → Bytes → Option Bytes) : Wallet × Outcome :=
  match extract raw with
  | none => (w, .rejectedBadMessage)
  | some req => walletStep w req signer

theorem routing_gate_spec (extract : Bytes → Option Request) :
    RoutingGateSpec extract (rawStep extract) := by
  intro signer w raw
  cases h : extract raw <;> simp [rawStep, h]

/-! ### What the user sees: the display determines the signed bytes -/

/-- The fields the device shows for an intent. -/
structure Shown where
  chainId : Nat
  to : Bytes
  value : Nat
  nonce : Nat
  data : Bytes
  deriving DecidableEq

/-- The display of the device: every field of the intent. -/
def shown (tx : Intent) : Shown := ⟨tx.chainId, tx.to, tx.value, tx.nonce, tx.data⟩

/-- The display is non-ambiguous on a set of intents when two intents that sign different bytes
    never look the same. -/
def DisplayNonAmbiguousOn (render : Intent → Shown) (txs : List Intent) : Prop :=
  ∀ tx₁ ∈ txs, ∀ tx₂ ∈ txs, appMessage tx₁ ≠ appMessage tx₂ → render tx₁ ≠ render tx₂

theorem shown_nonAmbiguous (txs : List Intent) : DisplayNonAmbiguousOn shown txs := by
  intro tx₁ _ tx₂ _ hne heq
  have h : tx₁ = tx₂ := by
    cases tx₁
    cases tx₂
    simp [shown] at heq
    simp_all
  exact hne (congrArg appMessage h)

/-- The request a confirmed intent produces: the 36 bytes of `appMessage`, nothing else. -/
def requestOf (tx : Intent) (confirmed : Bool) : Request := ⟨appMessage tx, confirmed⟩

end LeanKey.Spec
