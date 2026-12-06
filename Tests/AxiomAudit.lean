/-
  Tests.AxiomAudit: Kernel axiom audit across all public theorems in `Spec` and `Tests.Mutants`.

  Soundness gate: ONLY `propext` and `Quot.sound` may appear (`0 sorryAx`, `0 Classical.choice`, `0 native_decide`).
-/

import Spec
import Tests.Mutants

-- Public theorems in `Spec.lean`
#print axioms LeanKey.Spec.leanSphincsS_wire_layout
#print axioms LeanKey.Spec.leanSphincsS_sigBytes
#print axioms LeanKey.Spec.leanSphincsF_sigBytes
#print axioms LeanKey.Spec.leanSphincs_sigBytes
#print axioms LeanKey.Spec.leanSphincsS_verify_cost
#print axioms LeanKey.Spec.leanSphincsF_verify_cost
#print axioms LeanKey.Spec.leanSphincs_verify_cost
#print axioms LeanKey.Spec.leanSphincsS_light_cache_fits_16KiB
#print axioms LeanKey.Spec.leanSphincsS_standard_cache_fits_1MiB
#print axioms LeanKey.Spec.encodeAddress16_test_vector
#print axioms LeanKey.Spec.forsPos_injective
#print axioms LeanKey.Spec.forsAddress_injective
#print axioms LeanKey.Spec.wots_verify_steps_constant
#print axioms LeanKey.Spec.leanSphincsS_wots_verify_steps_eq_64
#print axioms LeanKey.Spec.counter_monotone_and_bounded
#print axioms LeanKey.Spec.twoPhase_no_counter_reuse
#print axioms LeanKey.Spec.routingGate_counter_monotone_and_bounded

-- Public `okWitness` and mutant refutation theorems in `Tests/Mutants.lean`
#print axioms LeanKey.Tests.Mutants.okWitness_ForsAddressSpec
#print axioms LeanKey.Tests.Mutants.okWitness_CollisionFreeOn
#print axioms LeanKey.Tests.Mutants.okWitness_wotsDigitsValid
#print axioms LeanKey.Tests.Mutants.okWitness_WotsCheckSpec
#print axioms LeanKey.Tests.Mutants.okWitness_WalletStepSpec
#print axioms LeanKey.Tests.Mutants.okWitness_WalletStep_reachable
#print axioms LeanKey.Tests.Mutants.okWitness_TwoPhaseCounterSpec
#print axioms LeanKey.Tests.Mutants.okWitness_DisplayNonAmbiguousOn
#print axioms LeanKey.Tests.Mutants.okWitness_RoutingGateSpec
#print axioms LeanKey.Tests.Mutants.okWitness_ComboHashLaneSpec
#print axioms LeanKey.Tests.Mutants.okWitness_ComboHashLane_roundtrip
#print axioms LeanKey.Tests.Mutants.refute_M1_forsDropLeafIdx
#print axioms LeanKey.Tests.Mutants.refute_M2a_wotsRangeBypass
#print axioms LeanKey.Tests.Mutants.refute_M2b_wotsSumBypass
#print axioms LeanKey.Tests.Mutants.refute_M3a_noCounterAdvance
#print axioms LeanKey.Tests.Mutants.refute_M3b_overBudget
#print axioms LeanKey.Tests.Mutants.refute_M4a_dropChainId
#print axioms LeanKey.Tests.Mutants.refute_M4b_dropDataHash
#print axioms LeanKey.Tests.Mutants.refute_M5_comboHashSymmetricLE
