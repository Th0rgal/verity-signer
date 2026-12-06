# Quorum Gate Q1 Dossier: Specification Minimalism, Mutant Fidelity & `LNTP v1` Contract

- **Repository**: `Th0rgal/leankey` (`leankey/` in shared workspace)
- **Covered Files**:
  1. `leankey/LeanKey/Params.lean` (191 LOC)
  2. `leankey/Spec.lean` (348 LOC)
  3. `leankey/Tests/Mutants.lean` (333 LOC)
  4. `leankey/Tests/AxiomAudit.lean` (48 LOC)
  5. `leankey/.turbo-lean/targets.json` (22 LOC)
  6. `leankey/plugins/bao1x/plugin.json` (171 LOC)
- **Upstream References Checked Locally**:
  - `refs/SPHINCS-/docs/leanSphincs-S-keccak.md` (wire format, offsets, 16-byte address, FORS `pos`, section 14 Light/Standard cache plans)
  - `refs/SPHINCS-/docs/SECURITY-REVIEW-2026-10.md` (finding `B-01`: FORS PRF position binding)
  - `refs/baochip-1x/rtl/modules/crypto_top/rtl/combohasha.sv` & `hashcore.sv` (lines 183 and 256-259: raw 24-round `Keccak-f[1600]` `HF_SHA3 = 6`, `d32 == 0` asymmetric `SEG_MSG` read vs `SEG_HOUT` write 32-bit word ordering)
  - `refs/xous-core/utralib/src/generated/bao1x.rs` (`HW_D11CTIME_BASE = 0xE0000000`, `HW_BIO_BDMA_BASE = 0x50124000`, `ONEWAY_START = 0x603DA000`)

## 1. Automated Kernel & Hygiene Receipts

- `turbo-lean build`: `BUILT & CACHED leankey (33 artifacts, 1244 ms), rc = 0, 0 warnings`
- `turbo-lean audit-spec Spec.lean`: `ok=true verdict=specs_audited audited=19 tight=19 vacuous=0 trivial=0 shadowed=0 forbidden_scope=0 stubs=0 warnings=0`
- `lake env lean Tests/AxiomAudit.lean`: 36 public theorems audited; axioms used are strictly subset of `{propext, Quot.sound}` (`0 sorryAx`, `0 Classical.choice`, `0 native_decide`).

## 2. Summary of Formal Contracts Under Review

1. **Section 1 (`Params.lean` & `Spec.lean`)**: Exact wire offsets (`offRho=0, offFors=16, offCounter=2720, offWots=2724, offAuth=3748, sigBytes=4164`), constant verifier call/permutation counts (`249/259`, `279/290`, `342/354`), and section 14 RRAM cache sizes (`16,384 B` Light, `1,048,560 B` Standard).
2. **Section 2 (`encodeAddress16`, `ForsAddressSpec`, `CollisionFreeOn`)**: 16-byte tweak encoding, injective FORS `(leafIdx, k, l, j)` binding (`forsAddress_injective`), and finite trace-scoped `CollisionFreeOn` (avoiding vacuous global hash injectivity).
3. **Section 3 (`wotsDigitsValid`, `WotsCheckSpec`, `wots_verify_steps_constant`)**: Base-`w` range and target-sum constraint plus proof that admissible codewords require a constant `l * (w - 1) - swn` (`64` for `leanSphincs-s`) verifier chain steps.
4. **Section 4 (`WalletStepSpec`, `TwoPhaseCounterSpec`, `twoPhase_no_counter_reuse`)**: Disjoint signing vs rejection branches with `s' = s` on every rejection, monotonic bounded counter progression, and two-phase hardware counter reservation (`commitCounter` before `computeSig`) preventing counter reuse across aborts.
5. **Section 5 (`DisplayNonAmbiguousOn`, `RoutingGateSpec`)**: Scoped confirmation-summary non-ambiguity over `TxIntentAdmitted` and explicit separation of raw USB parsing (`extractInTcb`) from pure Lean `WalletStepSpec`.
6. **Section 6 (`ComboHashLaneSpec`)**: Asymmetric 32-bit word-pair packing (`SEG_MSG` even=`lo32`, odd=`hi32` when `opt3MsgSwap=false`) and unpacking (`SEG_HOUT` even=`hi32`, odd=`lo32` when `opt3HoutSwap=false`) matching `hashcore.sv`.
7. **Bilateral Witnesses & Mutants (`Tests/Mutants.lean`)**: `okWitness_*` non-vacuity proofs for every contract plus kernel-checked refutations of `M1` (FORS `leafIdx` omission), `M2a/M2b` (WOTS+C range/sum omissions), `M3a/M3b` (missing counter increment and `<=` budget off-by-one), `M4a/M4b` (display `chainId`/`dataHash` omission), and `M5` (symmetric little-endian `SEG_HOUT` unpacking).

## 3. Quorum Review Questions (Constructive Specification Audit)

Please review the 6 covered files against the four Summit criteria (`Simplicity`, `No overlap`, `Scoped completeness`, and `Honest boundary disclosure`) and report:
1. Are any preconditions overly strong, conclusions overly weak, or clauses overlapping/redundant in `Spec.lean`?
2. Are any proofs in `Spec.lean` or `Tests/Mutants.lean` discharging "too easily" due to a modeling gap?
3. Does `ComboHashLaneSpec` accurately reflect `refs/baochip-1x/rtl/modules/crypto_top/rtl/hashcore.sv` lines 180-183 and 256-259 (`d32 == 0` for `HT_SHA3`)?
4. Does `plugins/bao1x/plugin.json` (`LNTP v1`) cleanly isolate Baochip-1x target concerns from `LeanKey/` with accurate Baochip-1x memory-map constants?
5. Classify every observation into `{Confirmed defect, Grey assumption, Boundary warning, Silent internal refactor}` with its evidence tier `{executable-reproduced, kernel-checked, source-derived, conditional-API-hazard, refuted, blocked}` and conclude with `VERDICT: PASS` or `VERDICT: CHANGES_REQUESTED`.
