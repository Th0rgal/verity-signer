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

/-- A signing request: the bytes to sign, and the bytes whose display the user approved on the
    device (`none` when the user declined). A signature needs the two to be the same bytes. -/
structure Request where
  message : Bytes
  approved : Option Bytes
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
  else if req.approved ≠ some req.message then (w, .rejectedUserDeclined)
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
    a request of the right length whose displayed bytes the user approved, and a budget that is not
    exhausted; it carries the next counter value and moves exactly one unit of budget from free to
    used. A lost signature moves exactly one unit from free to reserved. -/
def WalletStepSpec
    (step : Wallet → Request → (Nat → Bytes → Option Bytes) → Wallet × Outcome) : Prop :=
  ∀ (signer : Nat → Bytes → Option Bytes) (w : Wallet) (req : Request),
    w.budget ≤ w.profile.limit →
    let (w', out) := step w req signer
    (∀ counter sig, out = .signed counter sig →
      w.provisioned = true ∧ req.approved = some req.message ∧ req.message.length = MSG_LEN ∧
      w.budget < w.profile.limit ∧ counter = w.budget + 1 ∧ w' = { w with used := w.used + 1 } ∧
      signer counter req.message = some sig) ∧
    (out = .rejectedNotProvisioned → w.provisioned = false ∧ w' = w) ∧
    (out = .rejectedBadMessage → w.provisioned = true ∧ req.message.length ≠ MSG_LEN ∧ w' = w) ∧
    (out = .rejectedUserDeclined →
      w.provisioned = true ∧ req.message.length = MSG_LEN ∧ req.approved ≠ some req.message ∧
      w' = w) ∧
    (out = .rejectedBudgetExhausted →
      w.provisioned = true ∧ req.approved = some req.message ∧ req.message.length = MSG_LEN ∧
      w.profile.limit ≤ w.budget ∧ w' = w) ∧
    (out = .rejectedNoSignature →
      w.provisioned = true ∧ req.approved = some req.message ∧ req.message.length = MSG_LEN ∧
      w.budget < w.profile.limit ∧ signer (w.budget + 1) req.message = none ∧
      w' = { w with reserved := w.reserved + 1 })

theorem walletStep_spec : WalletStepSpec walletStep := by
  intro signer w req hb
  by_cases hp : w.provisioned
  · by_cases hm : req.message.length = MSG_LEN
    · by_cases hc : req.approved = some req.message
      · by_cases hl : w.profile.limit ≤ w.budget
        · simp [walletStep, reserve, hp, hm, hc, hl, -Nat.left_eq_add, -Nat.add_eq_left, -Nat.right_eq_add]
        · cases hs : signer (w.budget + 1) req.message with
          | none => simp [walletStep, reserve, commit, hp, hm, hc, hl, hs, -Nat.left_eq_add, -Nat.add_eq_left, -Nat.right_eq_add]; omega
          | some s => simp [walletStep, reserve, commit, hp, hm, hc, hl, hs, -Nat.left_eq_add, -Nat.add_eq_left, -Nat.right_eq_add]; omega
      · simp [walletStep, reserve, hp, hm, hc, -Nat.left_eq_add, -Nat.add_eq_left, -Nat.right_eq_add]
    · simp [walletStep, reserve, hp, hm, -Nat.left_eq_add, -Nat.add_eq_left, -Nat.right_eq_add]
  · simp [walletStep, reserve, hp, -Nat.left_eq_add, -Nat.add_eq_left, -Nat.right_eq_add]

/-- A step keeps the profile and the provisioning flag, never lowers the budget and never passes
    the limit. -/
theorem walletStep_frame (signer : Nat → Bytes → Option Bytes) (w : Wallet) (req : Request)
    (hb : w.budget ≤ w.profile.limit) :
    (walletStep w req signer).1.profile = w.profile ∧
    (walletStep w req signer).1.provisioned = w.provisioned ∧
    w.budget ≤ (walletStep w req signer).1.budget ∧
    (walletStep w req signer).1.budget ≤ w.profile.limit := by
  have hs := walletStep_spec signer w req hb
  cases h : walletStep w req signer with
  | mk w' out =>
    simp only [h] at hs
    rcases hs with ⟨hsg, hnp, hbm, hud, hbe, hns⟩
    cases out with
    | signed c s =>
      obtain ⟨-, -, -, hlt, -, rfl, -⟩ := hsg c s rfl
      simp [Wallet.budget] at hlt ⊢; omega
    | rejectedNotProvisioned => obtain ⟨-, rfl⟩ := hnp rfl; exact ⟨rfl, rfl, Nat.le_refl _, hb⟩
    | rejectedBadMessage => obtain ⟨-, -, rfl⟩ := hbm rfl; exact ⟨rfl, rfl, Nat.le_refl _, hb⟩
    | rejectedUserDeclined => obtain ⟨-, -, -, rfl⟩ := hud rfl; exact ⟨rfl, rfl, Nat.le_refl _, hb⟩
    | rejectedBudgetExhausted => obtain ⟨-, -, -, -, rfl⟩ := hbe rfl; exact ⟨rfl, rfl, Nat.le_refl _, hb⟩
    | rejectedNoSignature =>
      obtain ⟨-, -, -, hlt, -, rfl⟩ := hns rfl
      simp [Wallet.budget] at hlt ⊢; omega

/-- The signed case of `walletStep_spec`, read off a step. -/
theorem walletStep_signed {signer : Nat → Bytes → Option Bytes} {w w' : Wallet} {req : Request}
    {c : Nat} {sig : Bytes} (hb : w.budget ≤ w.profile.limit)
    (h : walletStep w req signer = (w', .signed c sig)) :
    req.approved = some req.message ∧ c = w.budget + 1 ∧ signer c req.message = some sig := by
  have hs := walletStep_spec signer w req hb
  simp only [h] at hs
  obtain ⟨-, ha, -, -, hc, -, hsig⟩ := hs.1 c sig rfl
  exact ⟨ha, hc, hsig⟩

/-! ### The routing gate: a frame is either parsed or refused, and nothing else reaches the wallet -/

/-- `extract` is the parser of the wire format and belongs to the trusted base. It yields the
    message bytes only: the approval never comes from the host. It is the bytes the device showed
    and the user approved on the device's own button (`none` when declined). A frame the parser
    refuses leaves the wallet untouched; a frame it accepts is routed to exactly one step, with the
    device's approval. -/
def RoutingGateSpec (extract : Bytes → Option Bytes)
    (rawStep : Wallet → Bytes → Option Bytes → (Nat → Bytes → Option Bytes) → Wallet × Outcome) :
    Prop :=
  ∀ signer w raw approved,
    match extract raw with
    | none => rawStep w raw approved signer = (w, .rejectedBadMessage)
    | some m => rawStep w raw approved signer = walletStep w ⟨m, approved⟩ signer

def rawStep (extract : Bytes → Option Bytes) (w : Wallet) (raw : Bytes) (approved : Option Bytes)
    (signer : Nat → Bytes → Option Bytes) : Wallet × Outcome :=
  match extract raw with
  | none => (w, .rejectedBadMessage)
  | some m => walletStep w ⟨m, approved⟩ signer

theorem routing_gate_spec (extract : Bytes → Option Bytes) :
    RoutingGateSpec extract (rawStep extract) := by
  intro signer w raw approved
  cases h : extract raw <;> simp only [rawStep, h]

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

/-- The display is faithful when it determines the intent: two intents that look the same are the
    same intent, so they mean the same and sign the same bytes. No hash assumption is needed. -/
def DisplayFaithful (render : Intent → Shown) : Prop :=
  ∀ tx₁ tx₂, render tx₁ = render tx₂ → tx₁ = tx₂

theorem shown_faithful : DisplayFaithful shown := by
  intro tx₁ tx₂ h
  cases tx₁; cases tx₂
  simp only [shown, Shown.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

instance (tx : Intent) : Decidable (Admitted tx) := by unfold Admitted; infer_instance

/-- One signing step on an intent shown on the device. An intent outside the wire widths is
    refused (so two intents that differ only above a field's width never sign the same bytes);
    otherwise the request is the 36 bytes of `appMessage`, approved when the user pressed accept
    on the display of that intent. -/
def intentStep (w : Wallet) (tx : Intent) (accept : Bool) (signer : Nat → Bytes → Option Bytes) :
    Wallet × Outcome :=
  if Admitted tx then
    walletStep w ⟨appMessage tx, if accept then some (appMessage tx) else none⟩ signer
  else (w, .rejectedBadMessage)

/-- A signature on an intent step signs exactly the bytes of an admitted intent the user accepted
    on its display. -/
theorem intentStep_signed {signer : Nat → Bytes → Option Bytes} {w w' : Wallet} {tx : Intent}
    {accept : Bool} {c : Nat} {sig : Bytes} (hb : w.budget ≤ w.profile.limit)
    (h : intentStep w tx accept signer = (w', .signed c sig)) :
    Admitted tx ∧ accept = true ∧ c = w.budget + 1 ∧ signer c (appMessage tx) = some sig := by
  unfold intentStep at h
  split at h
  · rename_i ha
    obtain ⟨happ, hc, hsig⟩ := walletStep_signed hb h
    refine ⟨ha, ?_, hc, hsig⟩
    cases accept
    · exact nomatch happ
    · rfl
  · exact nomatch (congrArg Prod.snd h)

/-- What an intent step owes: a signature only for an admitted intent the user accepted, under the
    next counter value, on its `appMessage`. -/
def IntentStepSpec
    (step : Wallet → Intent → Bool → (Nat → Bytes → Option Bytes) → Wallet × Outcome) : Prop :=
  ∀ signer w tx accept w' c sig, w.budget ≤ w.profile.limit →
    step w tx accept signer = (w', .signed c sig) →
    Admitted tx ∧ accept = true ∧ c = w.budget + 1 ∧ signer c (appMessage tx) = some sig

theorem intentStep_spec : IntentStepSpec intentStep :=
  fun _ _ _ _ _ _ _ hb h => intentStep_signed hb h

end LeanKey.Spec
