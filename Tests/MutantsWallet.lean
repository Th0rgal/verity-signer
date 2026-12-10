/-
  Tests.MutantsWallet: kernel-checked refutations of the intent step, the wallet step and the
  routing gate of `Spec.Wallet`. The witnesses and shared inputs live in `Tests.Mutants`.
-/

import Tests.Mutants

namespace LeanKey.Tests.MutantsWallet

open LeanKey
open LeanKey.Spec
open LeanKey.Tests.Mutants

/-! ## The display and the intent step -/

/-- `M21`: the display shows only the 36 signed bytes, not the fields. It passes the
    byte-level non-ambiguity check but not faithfulness: two intents whose fields differ would
    look alike as soon as their bytes collide, and the user never sees what they mean. -/
def mutantShownBytes (tx : Intent) : Shown := ⟨0, appMessage tx, 0, 0, []⟩

theorem okWitness_shownBytes_nonAmbiguous (txs : List Intent) :
    DisplayNonAmbiguousOn mutantShownBytes txs := by
  intro tx₁ _ tx₂ _ hne heq
  simp only [mutantShownBytes, Shown.mk.injEq] at heq
  exact hne heq.2.1

/-- A faithful display separates two intents whatever the hash does; the bytes-only display
    separates them only through the hash. Refuted on two intents with equal signed bytes:
    an intent whose chain id is one above the 32-bit range, which `be 4` truncates. -/
def txWrap : Intent := { txA with chainId := 1 + 2 ^ 32 }

theorem refute_M21_displayBytesOnly : ¬ DisplayFaithful mutantShownBytes := by
  intro hSpec
  have hm : appMessage txWrap = appMessage txA := by
    simp only [appMessage, txWrap, txA, intentBytes]
    congr 1
  have h := hSpec txWrap txA (by simp only [mutantShownBytes, hm])
  exact absurd h (by decide)

theorem okWitness_intent_refusesWrap :
    intentStep fresh txWrap true stub = (fresh, .rejectedBadMessage) := by
  unfold intentStep
  split
  · rename_i h; exact absurd h.1 (by decide)
  · rfl

/-- A signer that signs everything with the empty signature. -/
def stubAll : Nat → Bytes → Option Bytes := fun _ _ => some []

/-- A fresh wallet signs any approved message of the right length, with no hash evaluated. -/
theorem fresh_signs (m : Bytes) (hm : m.length = MSG_LEN) :
    walletStep fresh ⟨m, some m⟩ stubAll = ({ fresh with used := 1 }, .signed 1 []) := by
  unfold walletStep reserve
  have h1 : (fresh.provisioned = true) = True := eq_true rfl
  have h2 : (m.length ≠ MSG_LEN) = False := eq_false (fun h => h hm)
  have h3 : (some m ≠ some m) = False := eq_false (fun h => h rfl)
  simp only [h1, h2, h3, not_true_eq_false, ↓reduceIte, commit, stubAll]
  rfl

/-- `M22`: the intent step admits every chain id: `txWrap` signs the bytes of `txA` while the
    display shows chain `2 ^ 32 + 1`. -/
def mutantIntentNoAdmission (w : Wallet) (tx : Intent) (accept : Bool)
    (signer : Nat → Bytes → Option Bytes) : Wallet × Outcome :=
  walletStep w ⟨appMessage tx, if accept then some (appMessage tx) else none⟩ signer

theorem refute_M22_noAdmission : ¬ IntentStepSpec mutantIntentNoAdmission := by
  intro hSpec
  have hlen : (appMessage txWrap).length = MSG_LEN := appMessage_length _
  have hstep : mutantIntentNoAdmission fresh txWrap true stubAll =
      ({ fresh with used := 1 }, .signed 1 []) := fresh_signs _ hlen
  exact absurd (hSpec stubAll fresh txWrap true _ 1 [] (by decide) hstep).1.1 (by decide)

/-- `M23`: the intent step ignores the user's answer. -/
def mutantIntentIgnoresAccept (w : Wallet) (tx : Intent) (_accept : Bool)
    (signer : Nat → Bytes → Option Bytes) : Wallet × Outcome :=
  intentStep w tx true signer

theorem refute_M23_ignoresAccept : ¬ IntentStepSpec mutantIntentIgnoresAccept := by
  intro hSpec
  have hlen : (appMessage txA).length = MSG_LEN := appMessage_length _
  have hadm : Admitted txA := by unfold Admitted; decide
  have hstep : mutantIntentIgnoresAccept fresh txA false stubAll =
      ({ fresh with used := 1 }, .signed 1 []) := by
    unfold mutantIntentIgnoresAccept intentStep
    split
    · exact fresh_signs _ hlen
    · contradiction
  exact absurd (hSpec stubAll fresh txA false _ 1 [] (by decide) hstep).2.1 (by decide)

/-! ## Part 5: the wallet step and the routing gate -/

/-- `M11`: the wallet signs without advancing its counter. -/
def mutantStepNoAdvance (w : Wallet) (req : Request) (signer : Nat → Bytes → Option Bytes) :
    Wallet × Outcome :=
  if ¬ w.provisioned then (w, .rejectedNotProvisioned)
  else if req.message.length ≠ MSG_LEN then (w, .rejectedBadMessage)
  else if req.approved ≠ some req.message then (w, .rejectedUserDeclined)
  else if w.profile.limit ≤ w.budget then (w, .rejectedBudgetExhausted)
  else (w, .signed (w.budget + 1) ((signer (w.budget + 1) req.message).getD []))

theorem refute_M11_noCounterAdvance : ¬ WalletStepSpec mutantStepNoAdvance := by
  intro hSpec
  have h := (signed_of_spec hSpec stub fresh ask (by decide) fresh 1 [] (by decide)).2.2.2.2.2.1
  exact absurd h (by decide)

/-- `M12`: the budget check is off by one: the wallet signs at the limit. -/
def mutantStepOverBudget (w : Wallet) (req : Request) (signer : Nat → Bytes → Option Bytes) :
    Wallet × Outcome :=
  if ¬ w.provisioned then (w, .rejectedNotProvisioned)
  else if req.message.length ≠ MSG_LEN then (w, .rejectedBadMessage)
  else if req.approved ≠ some req.message then (w, .rejectedUserDeclined)
  else if w.profile.limit < w.budget then (w, .rejectedBudgetExhausted)
  else ({ w with used := w.used + 1 }, .signed (w.budget + 1) ((signer (w.budget + 1) req.message).getD []))

theorem refute_M12_overBudget : ¬ WalletStepSpec mutantStepOverBudget := by
  intro hSpec
  have h := (signed_of_spec hSpec stub full ask (by decide) { full with used := 340001 } 340001 []
    (by decide)).2.2.2.1
  exact absurd h (by decide)

/-- `M13`: the wallet signs without the confirmation of the user. -/
def mutantStepNoConfirm (w : Wallet) (req : Request) (signer : Nat → Bytes → Option Bytes) :
    Wallet × Outcome :=
  if ¬ w.provisioned then (w, .rejectedNotProvisioned)
  else if req.message.length ≠ MSG_LEN then (w, .rejectedBadMessage)
  else if w.profile.limit ≤ w.budget then (w, .rejectedBudgetExhausted)
  else ({ w with used := w.used + 1 }, .signed (w.budget + 1) ((signer (w.budget + 1) req.message).getD []))

theorem refute_M13_noConfirmation : ¬ WalletStepSpec mutantStepNoConfirm := by
  intro hSpec
  have h := (signed_of_spec hSpec stub fresh declined (by decide) { fresh with used := 1 } 1 []
    (by decide)).2.1
  exact absurd h (by decide)

/-- `M18`: the wallet signs when the user approved any bytes, not the bytes it signs. -/
def mutantStepAnyApproval (w : Wallet) (req : Request) (signer : Nat → Bytes → Option Bytes) :
    Wallet × Outcome :=
  walletStep w { req with approved := req.approved.map fun _ => req.message } signer

theorem refute_M18_approvalNotBound : ¬ WalletStepSpec mutantStepAnyApproval := by
  intro hSpec
  have h := (signed_of_spec hSpec stub fresh swapped (by decide) { fresh with used := 1 } 1 []
    (by decide)).2.1
  exact absurd h (by decide)

/-- `M19`: a signature consumes two units of budget. -/
def mutantStepDoubleBurn (w : Wallet) (req : Request) (signer : Nat → Bytes → Option Bytes) :
    Wallet × Outcome :=
  match walletStep w req signer with
  | (w', .signed c s) => ({ w' with reserved := w'.reserved + 1 }, .signed c s)
  | r => r

theorem refute_M19_doubleBurn : ¬ WalletStepSpec mutantStepDoubleBurn := by
  intro hSpec
  have h := (signed_of_spec hSpec stub fresh ask (by decide) { fresh with used := 1, reserved := 1 }
    1 [] (by decide)).2.2.2.2.2.1
  exact absurd h (by decide)

/-- `M14`: the routing gate ignores the parser and signs every frame of the right length. -/
def mutantRawStep (w : Wallet) (raw : Bytes) (approved : Option Bytes)
    (signer : Nat → Bytes → Option Bytes) : Wallet × Outcome :=
  walletStep w ⟨raw, approved⟩ signer

theorem refute_M14_routingBypass : ¬ RoutingGateSpec (fun _ => none) mutantRawStep := by
  intro hSpec
  have h := hSpec stub fresh (List.replicate MSG_LEN 0) (some (List.replicate MSG_LEN 0))
  dsimp only at h
  exact absurd h (by decide)

/-- `M20`: the routing gate takes the approval from the host frame (here: every frame is marked
    approved by the host), so a frame the user declined on the device still signs. -/
def mutantRawStepHostApproval (w : Wallet) (raw : Bytes) (_approved : Option Bytes)
    (signer : Nat → Bytes → Option Bytes) : Wallet × Outcome :=
  walletStep w ⟨raw, some raw⟩ signer

theorem refute_M20_hostApproval :
    ¬ RoutingGateSpec (fun raw => some raw) mutantRawStepHostApproval := by
  intro hSpec
  have h := hSpec stub fresh (List.replicate MSG_LEN 0) none
  dsimp only at h
  exact absurd h (by decide)

end LeanKey.Tests.MutantsWallet
