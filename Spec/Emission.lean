/-
  Spec.Emission: what leaves the device.

  The device holds the wallet state, the seed and a scratch buffer. Its key is derived from the seed
  under the profile fixed at provisioning, so the public key, the profile and the budget belong to
  the same key. The declassification policy: the only bytes derived from the seed that may leave
  are the public key and the output of `sign` on bytes the user approved under a fresh counter
  value. Everything else on the wire is public wallet state.
-/

import Spec.Lifecycle
import LeanKey.SelfTest

namespace LeanKey.Spec

open LeanKey

/-! ### Frames, inputs and the device -/

/-- A frame on the wire. -/
inductive Frame where
  | publicKey (pk : Bytes)
  | signature (counter : Nat) (sig : Bytes)
  | counter (counter : Nat)
  | status (code : Nat)
  | selfTest (passed : Bool)
  deriving DecidableEq

/-- What the host can ask. -/
inductive Input where
  | getKey
  | sign (req : Request)
  | boot
  deriving DecidableEq

/-- The device: the wallet state, the seed, and the scratch buffer. -/
structure Device where
  wallet : Wallet
  seed : Bytes
  scratch : Bytes
  deriving DecidableEq

/-- The key of the device: the seed under the pruning exponent of the provisioned profile. -/
def Device.key (d : Device) : Bytes × SecretKey := keygen d.seed d.wallet.profile.b

def Device.pk (d : Device) : Bytes := d.key.1

/-- The frames of an answer of the wallet. -/
def outcomeFrames : Outcome → List Frame
  | .signed counter sig => [.counter counter, .signature counter sig]
  | .rejectedNotProvisioned => [.status 1]
  | .rejectedUserDeclined => [.status 2]
  | .rejectedBudgetExhausted => [.status 3]
  | .rejectedBadMessage => [.status 4]
  | .rejectedNoSignature => [.status 5]

/-- One step: the scratch buffer is wiped, then the answer is sent. -/
def deviceStep (d : Device) : Input → Device × List Frame
  | .getKey => ({ d with scratch := [] },
      if d.wallet.provisioned then [.publicKey d.pk] else [.status 1])
  | .sign req =>
      let (w', out) := walletStep d.wallet req (fun _ m => sign d.key.2 m)
      ({ d with wallet := w', scratch := [] }, outcomeFrames out)
  | .boot => ({ d with scratch := [] }, [.selfTest (decide (SelfTest.selfTest = 1))])

/-! ### The obligations of one step -/

/-- The frames a device in state `d` may send for input `i`: its public key; a signature of its
    key on bytes the user approved, under the next counter value; that counter value; one of the
    five status codes; the flag of the power-on self-test. -/
def Admissible (d : Device) (i : Input) : Frame → Prop
  | .publicKey out => out = d.pk
  | .signature c sig => ∃ req, i = .sign req ∧ req.approved = some req.message ∧
      c = d.wallet.budget + 1 ∧ sign d.key.2 req.message = some sig
  | .counter c => c = d.wallet.budget + 1
  | .status code => 1 ≤ code ∧ code ≤ 5
  | .selfTest passed => passed = decide (SelfTest.selfTest = 1)

/-- What the device owes on every step:
    * every frame is admissible;
    * the frames and the next wallet state depend on the wallet state, the public key and the
      signing function only: two devices that agree on those send the same frames and move to
      the same wallet state, whatever their seed and scratch hold (so no secret can be parked in
      the wallet state and sent on a later step);
    * the step keeps the seed and the profile (so the key), stays inside the budget, and leaves
      the scratch buffer wiped. -/
def EmissionSpec (step : Device → Input → Device × List Frame) : Prop :=
  (∀ d i, d.wallet.budget ≤ d.wallet.profile.limit → ∀ f ∈ (step d i).2, Admissible d i f) ∧
  (∀ d₁ d₂ i, d₁.wallet = d₂.wallet → d₁.pk = d₂.pk → (∀ m, sign d₁.key.2 m = sign d₂.key.2 m) →
    (step d₁ i).2 = (step d₂ i).2 ∧ (step d₁ i).1.wallet = (step d₂ i).1.wallet) ∧
  (∀ d i, d.wallet.budget ≤ d.wallet.profile.limit →
    (step d i).1.seed = d.seed ∧ (step d i).1.wallet.profile = d.wallet.profile ∧
    (step d i).1.wallet.budget ≤ (step d i).1.wallet.profile.limit ∧ (step d i).1.scratch = [])

theorem outcomeFrames_admissible (d : Device) (req : Request)
    (hb : d.wallet.budget ≤ d.wallet.profile.limit) :
    ∀ f ∈ outcomeFrames (walletStep d.wallet req (fun _ m => sign d.key.2 m)).2,
      Admissible d (.sign req) f := by
  cases h : walletStep d.wallet req (fun _ m => sign d.key.2 m) with
  | mk w' out =>
    cases out with
    | signed c sig =>
      obtain ⟨ha, hc, hsig⟩ := walletStep_signed hb h
      intro f hf
      simp only [outcomeFrames, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact hc
      · exact ⟨req, rfl, ha, hc, hsig⟩
    | _ => intro f hf; simp only [outcomeFrames, List.mem_singleton] at hf; subst hf; exact ⟨by decide, by decide⟩

theorem emission_spec : EmissionSpec deviceStep := by
  refine ⟨?_, ?_, ?_⟩
  · intro d i hb f hf
    cases i with
    | getKey =>
      by_cases hp : d.wallet.provisioned
      · simp only [deviceStep, hp, ↓reduceIte, List.mem_singleton] at hf; subst hf; rfl
      · simp [deviceStep, hp] at hf; subst hf; exact ⟨by decide, by decide⟩
    | sign req => exact outcomeFrames_admissible d req hb f hf
    | boot => simp only [deviceStep, List.mem_singleton] at hf; subst hf; rfl
  · intro d₁ d₂ i hw hpk hsign
    cases i with
    | getKey => simp only [deviceStep, hw, hpk, and_self]
    | sign req =>
      have : (fun (_ : Nat) m => sign d₁.key.2 m) = (fun _ m => sign d₂.key.2 m) :=
        funext fun _ => funext hsign
      simp only [deviceStep, hw, this, and_self]
    | boot => exact ⟨rfl, hw⟩
  · intro d i hb
    cases i with
    | getKey => exact ⟨rfl, rfl, hb, rfl⟩
    | sign req =>
      have hf := walletStep_frame (fun _ m => sign d.key.2 m) d.wallet req hb
      exact ⟨rfl, hf.1, hf.1 ▸ hf.2.2.2, rfl⟩
    | boot => exact ⟨rfl, rfl, hb, rfl⟩

/-! ### A whole trace -/

/-- The frames of a run of inputs, in order. -/
def trace (step : Device → Input → Device × List Frame) : Device → List Input → List Frame
  | _, [] => []
  | d, i :: is => (step d i).2 ++ trace step (step d i).1 is

/-- What may leave over a whole life of a device `d₀`: its public key, signatures of its key, and
    public data. -/
def Leakable (d₀ : Device) : Frame → Prop
  | .publicKey out => out = d₀.pk
  | .signature _ sig => ∃ m, sign d₀.key.2 m = some sig
  | _ => True

theorem admissible_leakable {d : Device} {i : Input} {f : Frame} (h : Admissible d i f) :
    Leakable d f := by
  cases f with
  | publicKey out => exact h
  | signature c sig => obtain ⟨req, -, -, -, hs⟩ := h; exact ⟨req.message, hs⟩
  | _ => trivial

/-- Every frame of every trace of a step that meets the spec is leakable for the starting device:
    the key never changes along the trace, so neither does what may leave. -/
theorem trace_leakable {step : Device → Input → Device × List Frame} (hS : EmissionSpec step) :
    ∀ (is : List Input) (d : Device), d.wallet.budget ≤ d.wallet.profile.limit →
      ∀ f ∈ trace step d is, Leakable d f
  | [], _, _, f, hf => nomatch hf
  | i :: is, d, hb, f, hf => by
      rcases List.mem_append.mp hf with hf | hf
      · exact admissible_leakable (hS.1 d i hb f hf)
      · obtain ⟨hseed, hprof, hb', -⟩ := hS.2.2 d i hb
        have hkey : (step d i).1.key = d.key := by
          simp only [Device.key, hseed, hprof]
        have h := trace_leakable hS is (step d i).1 hb' f hf
        cases f with
        | publicKey out => exact (h.trans (congrArg Prod.fst hkey))
        | signature c sig => rw [Leakable, hkey] at h; exact h
        | _ => trivial

/-- The public view of a device: its wallet state, its public key and its signing function. -/
def SameView (d₁ d₂ : Device) : Prop :=
  d₁.wallet = d₂.wallet ∧ d₁.pk = d₂.pk ∧ ∀ m, sign d₁.key.2 m = sign d₂.key.2 m

/-- Noninterference over whole traces: two devices with the same public view send the same frames
    on every run of inputs, whatever their seeds and scratch buffers hold. So the only secret
    bytes that ever leave are those inside the public key and the signatures. -/
theorem trace_noninterference {step : Device → Input → Device × List Frame}
    (hS : EmissionSpec step) :
    ∀ (is : List Input) (d₁ d₂ : Device), d₁.wallet.budget ≤ d₁.wallet.profile.limit →
      d₂.wallet.budget ≤ d₂.wallet.profile.limit → SameView d₁ d₂ →
      trace step d₁ is = trace step d₂ is
  | [], _, _, _, _, _ => rfl
  | i :: is, d₁, d₂, h₁, h₂, ⟨hw, hpk, hsg⟩ => by
      obtain ⟨hf, hw'⟩ := hS.2.1 d₁ d₂ i hw hpk hsg
      obtain ⟨hs₁, hp₁, hb₁, -⟩ := hS.2.2 d₁ i h₁
      obtain ⟨hs₂, hp₂, hb₂, -⟩ := hS.2.2 d₂ i h₂
      have k₁ : (step d₁ i).1.key = d₁.key := by simp only [Device.key, hs₁, hp₁]
      have k₂ : (step d₂ i).1.key = d₂.key := by simp only [Device.key, hs₂, hp₂]
      have hv : SameView (step d₁ i).1 (step d₂ i).1 :=
        ⟨hw', by simp only [Device.pk, k₁, k₂]; exact hpk, fun m => by rw [k₁, k₂]; exact hsg m⟩
      simp only [trace, hf, trace_noninterference hS is _ _ hb₁ hb₂ hv]

theorem deviceStep_noninterference (is : List Input) (d₁ d₂ : Device)
    (h₁ : d₁.wallet.budget ≤ d₁.wallet.profile.limit)
    (h₂ : d₂.wallet.budget ≤ d₂.wallet.profile.limit) (hv : SameView d₁ d₂) :
    trace deviceStep d₁ is = trace deviceStep d₂ is :=
  trace_noninterference emission_spec is d₁ d₂ h₁ h₂ hv

theorem deviceStep_leakable (is : List Input) (d : Device)
    (hb : d.wallet.budget ≤ d.wallet.profile.limit) :
    ∀ f ∈ trace deviceStep d is, Leakable d f :=
  trace_leakable emission_spec is d hb

end LeanKey.Spec
