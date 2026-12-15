/-
  Tests.MutantsEmission: reachability witnesses and kernel-checked refutations of `Spec.Emission`
  and `Spec.Lifecycle`.

  The mutants are realistic leak and bookkeeping faults of a signer: a public key frame that
  echoes the seed, a refusal that carries signing output, a step that moves the seed into a public
  slot, a step that does not wipe the scratch buffer, a signature on bytes the user did not
  approve, a reset that gives its reservation back, a second provisioning that resets the budget.
-/

import Spec.Emission
import Spec.Fast.Sign

namespace LeanKey.Tests.MutantsEmission

open LeanKey
open LeanKey.Spec

/-! ## Part 1: the frames are reachable -/

/-- A seed of 32 bytes. -/
def seed : Bytes := List.replicate 32 7

/-- A provisioned device of the standard profile. -/
def dev : Device := { wallet := provisioned .standard, seed := seed, scratch := [] }

/-- A request whose displayed bytes the user approved. -/
def ask : Request := { message := List.replicate MSG_LEN 0, approved := some (List.replicate MSG_LEN 0) }

theorem okWitness_key : (deviceStep dev .getKey).2 = [.publicKey dev.pk] := rfl

theorem okWitness_declined :
    (deviceStep dev (.sign { ask with approved := none })).2 = [.status 2] := by
  simp [deviceStep, walletStep, reserve, dev, ask, provisioned, outcomeFrames, MSG_LEN]

theorem okWitness_wipe : (deviceStep { dev with scratch := [1, 2] } .boot).1.scratch = [] := rfl

theorem okWitness_reset_consumes :
    (eventStep (fun _ _ => none) (provisioned .standard) (.reset ask)).1.budget = 1 := by decide

/-! ## Part 2: the emission mutants -/

/-- `E1`: the public key frame echoes the seed. -/
def mutantSeedEcho (d : Device) : Input → Device × List Frame
  | .getKey => ({ d with scratch := [] }, [.publicKey (d.pk ++ d.seed)])
  | i => deviceStep d i

theorem refute_E1_seedEcho : ¬ EmissionSpec mutantSeedEcho := by
  intro hSpec
  have h : dev.pk ++ seed = dev.pk :=
    hSpec.1 dev .getKey (by decide) (.publicKey (dev.pk ++ seed)) (by simp [mutantSeedEcho, dev])
  have hlen := congrArg List.length h
  rw [List.length_append] at hlen
  have hseed : seed.length = 32 := List.length_replicate
  omega

/-- `E2`: the boot answer carries the seed in a status frame. -/
def mutantStatusSeed (d : Device) : Input → Device × List Frame
  | .boot => ({ d with scratch := [] }, [.status (toNat d.seed)])
  | i => deviceStep d i

theorem refute_E2_statusSeed : ¬ EmissionSpec mutantStatusSeed := by
  intro hSpec
  have h := hSpec.1 dev .boot (by decide) (.status (toNat seed)) (by simp [mutantStatusSeed, dev])
  exact absurd h.2 (by decide)

/-- `E6`: a fault path encodes the scratch buffer in the choice of status code: the codes are all
    legal, but the frames now depend on a secret buffer. -/
def mutantStatusScratch (d : Device) : Input → Device × List Frame
  | .boot => ({ d with scratch := [] }, [.status (if d.scratch = [] then 1 else 2)])
  | i => deviceStep d i

theorem refute_E6_statusScratch : ¬ EmissionSpec mutantStatusScratch := by
  intro hSpec
  have h := (hSpec.2.1 dev { dev with scratch := [1] } .boot rfl rfl (fun _ => rfl)).1
  exact absurd h (by decide)

/-- `E7` (Astra, Q1 round 2): a step parks a secret bit (is the scratch buffer empty?) in the
    public wallet state and reports it on the next step. Each frame is admissible and depends only
    on the public view, but the next wallet state does not. -/
def mutantParkScratch (d : Device) (_ : Input) : Device × List Frame :=
  ({ wallet := { d.wallet with used := (if d.scratch = [] then 0 else 1), reserved := 0 },
      seed := d.seed, scratch := [] },
   [.status (if d.wallet.used = 0 then 1 else 2)])

theorem refute_E7_parkScratch : ¬ EmissionSpec mutantParkScratch := by
  intro hSpec
  have h := (hSpec.2.1 dev { dev with scratch := [1] } .boot rfl rfl (fun _ => rfl)).2
  have h' : (0 : Nat) = 1 := congrArg Wallet.used h
  exact absurd h' (by decide)

/-- `E3`: a step moves the seed into the scratch buffer and keeps it there. -/
def mutantNoWipe (d : Device) (i : Input) : Device × List Frame :=
  ({ (deviceStep d i).1 with scratch := d.seed }, (deviceStep d i).2)

theorem refute_E3_noWipe : ¬ EmissionSpec mutantNoWipe := by
  intro hSpec
  have h := (hSpec.2.2 dev .boot (by decide)).2.2.2
  exact absurd h (by decide)

/-- `E4`: a step replaces the seed (for instance by the public key buffer), so the next key frame
    and every later signature come from another key. -/
def mutantSeedSwap (d : Device) (i : Input) : Device × List Frame :=
  ({ (deviceStep d i).1 with seed := [] }, (deviceStep d i).2)

theorem refute_E4_seedSwap : ¬ EmissionSpec mutantSeedSwap := by
  intro hSpec
  have h := (hSpec.2.2 dev .boot (by decide)).1
  exact absurd h (by decide)

/-! ## Part 3: the lifecycle mutants -/

/-- `L1`: a reset gives its reservation back. -/
def mutantResetReleases (signer : Nat → Bytes → Option Bytes) (w : Wallet) :
    Event → Wallet × Option Outcome
  | .reset _ => (w, none)
  | e => eventStep signer w e

theorem refute_L1_resetReleases : ¬ LifecycleSpec mutantResetReleases := by
  intro hSpec
  have h := (hSpec.1 (fun _ _ => none) (provisioned .standard) ask 1 (by decide)).1
  exact absurd h (by decide)

/-- `L2`: a second provisioning starts a fresh budget under a new profile. -/
def mutantReprovision (signer : Nat → Bytes → Option Bytes) (w : Wallet) :
    Event → Wallet × Option Outcome
  | .provision p => (provisioned p, none)
  | e => eventStep signer w e

theorem refute_L2_reprovision : ¬ LifecycleSpec mutantReprovision := by
  intro hSpec
  have h := hSpec.2.1 (fun _ _ => none) { provisioned .standard with used := 5 } .standard rfl
  exact absurd h (by decide)

open LeanKey.Fast _root_.Spec.Fast in
theorem refute_seal_on_error (s : Buf) :
    let failed := store s 65536 0
    let result := signF failed
    let checked := if load result 646 ≠ 0 then refuseDemo result else sealReply result
    replySize checked = 0 ∧ replySize (sealReply result) = 5646 := by
  have marked : at_ (store s 65536 0) 646 ≠ 0 := by
    change at_ (store s 646 1) 646 ≠ 0
    rw [store_at _ _ _ (by decide), ite_eq_left (by decide)]; decide
  refine ⟨(sign_marked _ marked).2.1, ?_⟩
  rw [replySize, flag_read, sealReply_at _ _ (by decide)]
  simp

end LeanKey.Tests.MutantsEmission
