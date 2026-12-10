/-
  Tests.MutantsEmission: reachability witnesses and kernel-checked refutations of `Spec.Emission`.

  The mutants are realistic leak paths of a signer: a public key frame that echoes the seed, a
  refusal that carries the randomizer secret, a fault path that dumps the scratch buffer, and a step
  that does not wipe it.
-/

import Spec.Emission

namespace LeanKey.Tests.MutantsEmission

open LeanKey
open LeanKey.Spec

/-! ## Part 1: the frames are reachable -/

/-- A seed of 32 bytes. -/
def seed : Bytes := List.replicate 32 7

theorem okWitness_emit_key : emit (deviceOf seed 10) .key = [.publicKey (keygen seed 10).1] := rfl

theorem okWitness_emit_signed (c : Nat) (sig : Bytes) :
    emit (deviceOf seed 10) (.result (.signed c sig)) = [.counter c, .signature c sig] := rfl

theorem okWitness_emit_refused :
    emit (deviceOf seed 10) (.result .rejectedUserDeclined) = [.status 2] := rfl

theorem okWitness_wipe : (deviceStep { deviceOf seed 10 with scratch := [1, 2] } .key).1.scratch = [] :=
  rfl

/-! ## Part 2: the leak paths -/

/-- The step of an emission. -/
def stepOf (emit : Device → Reply → List Frame) (d : Device) (r : Reply) : Device × List Frame :=
  ({ d with scratch := [] }, emit d r)

/-- `E1`: the public key frame echoes the seed. -/
def mutantFramesSeedEcho (d : Device) : Reply → List Frame
  | .key => [.publicKey (d.pk ++ d.seed)]
  | r => framesOf d r

theorem refute_E1_seedEcho : ¬ EmissionSpec (mutantFramesSeedEcho) (stepOf mutantFramesSeedEcho) := by
  intro hSpec
  have h : (keygen seed 10).1 ++ seed = (keygen seed 10).1 :=
    hSpec.1 (deviceOf seed 10) .key trivial (.publicKey ((keygen seed 10).1 ++ seed))
      (by simp [mutantFramesSeedEcho, deviceOf])
  have hlen := congrArg List.length h
  rw [List.length_append, publicKey_length] at hlen
  have hseed : seed.length = 32 := List.length_replicate
  omega

/-- `E2`: a refusal carries the randomizer secret in a signature frame. -/
def mutantFramesPrf (d : Device) : Reply → List Frame
  | .result .rejectedNoSignature => [.status 5, .signature 0 d.prf]
  | r => framesOf d r

theorem refute_E2_prfOnRefusal : ¬ EmissionSpec (mutantFramesPrf) (stepOf mutantFramesPrf) := by
  intro hSpec
  have h : ((keygen [] 10).2).prf.length = SIG :=
    hSpec.1 (deviceOf [] 10) (.result .rejectedNoSignature) trivial
      (.signature 0 ((keygen [] 10).2).prf) (by simp [mutantFramesPrf, deviceOf])
  rw [keygen_prf_length] at h
  exact absurd h (by decide)

/-- `E3`: the fault path dumps the scratch buffer in a status frame. -/
def mutantFramesScratch (d : Device) : Reply → List Frame
  | .result .rejectedNoSignature => [.status 5, .status (toNat d.scratch)]
  | r => framesOf d r

theorem refute_E3_scratchDump : ¬ EmissionSpec (mutantFramesScratch) (stepOf mutantFramesScratch) := by
  intro hSpec
  have h := hSpec.2.1 { deviceOf [] 10 with scratch := [] } { deviceOf [] 10 with scratch := [1] }
    (.result .rejectedNoSignature) rfl
  exact absurd h (by decide)

/-- `E4`: the step does not wipe the scratch buffer. -/
def mutantStepNoWipe (d : Device) (r : Reply) : Device × List Frame := (d, emit d r)

theorem refute_E4_noWipe : ¬ EmissionSpec emit mutantStepNoWipe := by
  intro hSpec
  have h := (hSpec.2.2 { deviceOf [] 10 with scratch := [1] } .key).1
  exact absurd h (by decide)

end LeanKey.Tests.MutantsEmission
