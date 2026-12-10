/-
  Spec.Emission: what leaves the device.

  The device holds a public key, the seed, the randomizer secret and a scratch buffer. The frames
  it sends are a function of the public key and of the answer to the host, and of nothing else.
-/

import Spec.Wallet

namespace LeanKey.Spec

open LeanKey

/-! ### Frames and answers -/

/-- A frame on the wire. -/
inductive Frame where
  | publicKey (pk : Bytes)
  | signature (counter : Nat) (sig : Bytes)
  | counter (counter : Nat)
  | status (code : Nat)
  | selfTest (passed : Bool)
  deriving DecidableEq

/-- What the host asked for. -/
inductive Reply where
  | key
  | result (out : Outcome)
  | boot (passed : Bool)
  deriving DecidableEq

/-- An answer is well formed when a signature has the pinned length. -/
def ReplyWellFormed : Reply → Prop
  | .result (.signed _ sig) => sig.length = SIG
  | _ => True

/-- The frames a device may send: a public key frame carries exactly the public key of the
    device, a signature frame carries exactly `SIG` bytes. -/
def Admissible (pk : Bytes) : Frame → Prop
  | .publicKey out => out = pk
  | .signature _ sig => sig.length = SIG
  | .counter _ => True
  | .status _ => True
  | .selfTest _ => True

/-! ### The device and its emission -/

/-- The device: its public key, the seed and the randomizer secret, and the scratch buffer. -/
structure Device where
  pk : Bytes
  seed : Bytes
  prf : Bytes
  scratch : Bytes
  deriving DecidableEq

/-- The device that holds the key of a seed. -/
def deviceOf (S : Bytes) (b : Nat) : Device :=
  { pk := (keygen S b).1, seed := S, prf := ((keygen S b).2).prf, scratch := [] }

/-- The frames a device sends for an answer. -/
def framesOf (d : Device) : Reply → List Frame
  | .key => [.publicKey d.pk]
  | .result (.signed counter sig) => [.counter counter, .signature counter sig]
  | .result .rejectedNotProvisioned => [.status 1]
  | .result .rejectedUserDeclined => [.status 2]
  | .result .rejectedBudgetExhausted => [.status 3]
  | .result .rejectedBadMessage => [.status 4]
  | .result .rejectedNoSignature => [.status 5]
  | .boot passed => [.selfTest passed]

/-- The emission of a device. -/
def emit (d : Device) (r : Reply) : List Frame := framesOf d r

/-- One step of the device: it answers and wipes its scratch buffer. -/
def deviceStep (d : Device) (r : Reply) : Device × List Frame :=
  ({ d with scratch := [] }, emit d r)

/-! ### The obligations -/

/-- What the device owes on every answer:
    * every frame of a well-formed answer is admissible for the public key of the device;
    * two devices with the same public key send the same frames, whatever their seed, randomizer
      secret and scratch buffer hold;
    * a step wipes the scratch buffer and sends what the emission says. -/
def EmissionSpec (emit : Device → Reply → List Frame)
    (step : Device → Reply → Device × List Frame) : Prop :=
  (∀ d r, ReplyWellFormed r → ∀ f ∈ emit d r, Admissible d.pk f) ∧
  (∀ d₁ d₂ r, d₁.pk = d₂.pk → emit d₁ r = emit d₂ r) ∧
  (∀ d r, (step d r).1.scratch = [] ∧ (step d r).2 = emit d r)

theorem frames_admissible (d : Device) (r : Reply) (h : ReplyWellFormed r) :
    ∀ f ∈ framesOf d r, Admissible d.pk f := by
  cases r with
  | key => intro f hf; simp [framesOf] at hf; subst hf; rfl
  | boot passed => intro f hf; simp [framesOf] at hf; subst hf; trivial
  | result out =>
    cases out with
    | signed counter sig =>
      intro f hf
      simp [framesOf] at hf
      rcases hf with rfl | rfl
      · trivial
      · exact h
    | rejectedNotProvisioned => intro f hf; simp [framesOf] at hf; subst hf; trivial
    | rejectedUserDeclined => intro f hf; simp [framesOf] at hf; subst hf; trivial
    | rejectedBudgetExhausted => intro f hf; simp [framesOf] at hf; subst hf; trivial
    | rejectedBadMessage => intro f hf; simp [framesOf] at hf; subst hf; trivial
    | rejectedNoSignature => intro f hf; simp [framesOf] at hf; subst hf; trivial

/-- The frames of a device do not depend on its seed, its randomizer secret or its scratch
    buffer. -/
theorem emit_nonInterference (d₁ d₂ : Device) (r : Reply) (h : d₁.pk = d₂.pk) :
    emit d₁ r = emit d₂ r := by
  cases r with
  | key => simp [emit, framesOf, h]
  | boot passed => rfl
  | result out => cases out <;> rfl

theorem deviceStep_wipes (d : Device) (r : Reply) :
    (deviceStep d r).1.scratch = [] ∧ (deviceStep d r).2 = emit d r := ⟨rfl, rfl⟩

theorem emission_spec : EmissionSpec emit deviceStep :=
  ⟨fun d r h f hf => frames_admissible d r h f hf, emit_nonInterference, deviceStep_wipes⟩

/-! ### The wallet on the device -/

/-- The answers of the wallet under a well-formed key are well formed: a signature has `SIG`
    bytes. -/
theorem result_wellFormed (sk : SecretKey) (hw : KeyWellFormed sk) (hb : sk.b ≤ 18)
    (w : Wallet) (req : Request) (hlim : w.budget ≤ w.profile.limit) :
    ReplyWellFormed (.result (walletStep w req (fun _ m => sign sk m)).2) := by
  cases h : walletStep w req (fun _ m => sign sk m) with
  | mk w' out =>
    have hs := walletStep_spec (fun _ m => sign sk m) w req hlim
    simp only [h] at hs
    cases out with
    | signed counter sig => exact sign_length hw hb (hs.2.2.2.2.1 counter sig rfl).2.2.2.2.2.2
    | rejectedNotProvisioned => trivial
    | rejectedUserDeclined => trivial
    | rejectedBudgetExhausted => trivial
    | rejectedBadMessage => trivial
    | rejectedNoSignature => trivial

/-- Every frame the device sends for the answer of the wallet to a request is admissible. -/
theorem result_frames_admissible (d : Device) (sk : SecretKey) (hw : KeyWellFormed sk)
    (hb : sk.b ≤ 18) (w : Wallet) (req : Request) (hlim : w.budget ≤ w.profile.limit) :
    ∀ f ∈ emit d (.result (walletStep w req (fun _ m => sign sk m)).2), Admissible d.pk f :=
  emission_spec.1 d _ (result_wellFormed sk hw hb w req hlim)

end LeanKey.Spec
