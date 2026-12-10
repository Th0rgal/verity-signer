# Gate Q1 dossier: the contract of the signer at the pinned revision

This replaces the dossier of the previous design (16-byte hashes, base-4 digits, Solidity verifier).

## Pins

| Item | Value |
|---|---|
| Repository | `Th0rgal/leankey`, commit `70115b81816a04c712c366af4ff6037c292f24a1` (signed, ED25519) |
| Upstream | `ethereum/lean-sphincs` at `86b9b9b59cb34ffb167fa28fb883d322c7a8bb67`, vendored in `refs/lean-sphincs/` with `SHA256SUMS` |
| Lean | 4.35.0 |
| Gate text | `PLAN.md`, section Q1; rules in `AGENTS.md` |

## Covered files

| File | LOC | Role |
|---|---|---|
| `LeanKey/Params.lean` | 102 | parameters, addresses, `th`, `chunks`, `secrets` |
| `LeanKey/Wots.lean`, `Fors.lean`, `Scheme.lean` | 80, 41, 129 | the port of `formal/Scheme/Spec.lean` |
| `LeanKey/SelfTest.lean` | 49 | power-on self-test (replaces the WOTS base-4 boot check) |
| `Spec/Bytes.lean`, `Spec/Signer.lean` | 313, 326 | length and encoding lemmas |
| `Spec.lean` | 244 | layout, address, signer pair, WOTS+C digits, intent mapping, lane order |
| `Spec/Wallet.lean` | 282 | two-phase budget, runs, routing gate, display |
| `Spec/Emission.lean` | 150 | what may leave the device |
| `Tests/Mutants.lean`, `Tests/MutantsEmission.lean` | 311, 84 | witnesses and refutations |
| `Tests/SelfTest.lean`, `Tests/AxiomAudit.lean` | | self-test guards, generated axiom audit |
| `scripts/axiom_audit.py` | | the axiom gate |

Every Lean module is at most 350 lines.

## Clauses and their theorems

| PLAN Q1 item | Clause | Theorem on the implementation |
|---|---|---|
| 18-byte nodes, 36-byte key and message, layout of 5,646 bytes | `sig_layout`, `sig_offsets` | `decide` on the parameters |
| Profiles: standard `b = 10`, limit 340,000; automated `b = 18`, limit 32,610,000 | `profile_standard`, `profile_automated` | kept nodes 2,047 and 524,287 |
| 22-byte big-endian typed address | `AddressSpec` (length 22, injective on field ranges) | `address_spec` |
| Signer pair | `SignerSpec` (key 36 bytes, `b` and `prf` recorded, signatures `SIG` bytes for `MSG_LEN` messages, verifier accepts only those lengths) | `signer_spec` |
| WOTS+C digit validity | `WotsDigitSpec` (a one-time key is recovered only when the 36 digits are `< 16` and sum to 340) | `wots_digit_spec` |
| Application mapping into 36 bytes | `MappingSpec` (length 36; chain id readable from the first 4 bytes; different chains give different bytes with no hash assumption; same chain, different intents give different bytes under `CollisionFreeOn` of the footprint) | `mapping_spec` |
| Confirmation bound to those bytes and their meaning | `DisplayNonAmbiguousOn` (two intents that sign different bytes are never shown alike) | `shown_nonAmbiguous` |
| Atomic budget reservation | `WalletStepSpec` (refusals leave the state unchanged; a signature needs provisioned, confirmed, right length, budget left; it carries counter `budget + 1`; a failed signer keeps the reservation consumed) | `walletStep_spec`, `run_counters_increasing`, `twoPhase_no_counter_reuse` |
| Only parsed requests reach the signer | `RoutingGateSpec` | `routing_gate_spec` |
| What may leave the device | `EmissionSpec` (every frame is admissible for the device's public key; frames are equal for any two devices with the same public key, whatever their seed, PRF secret and scratch; each step wipes the scratch buffer) | `emission_spec`, `result_frames_admissible` |
| Hardware lane order | `ComboHashLaneSpec` | `comboHash_lane_spec` |

## Mutants (all kernel-checked)

| Id | Mutant | Refutes |
|---|---|---|
| M1 | address drops the type byte | `AddressSpec` |
| M2 | keygen returns an empty key | `SignerSpec` |
| M3 | signer returns the seed | `SignerSpec` |
| M4 | signer ignores the message length | `SignerSpec` |
| M5 | verifier accepts everything | `SignerSpec` |
| M6 (two) | signed bytes carry a fixed chain id | `MappingSpec` clauses 2 and 3 |
| M7 | wallet signs the raw intent | `MappingSpec` clause 1 |
| M8 | signed bytes drop the calldata | `MappingSpec` clause 4, conditional |
| M9 | display drops the chain id | `DisplayNonAmbiguousOn` |
| M10 | display drops the calldata | `DisplayNonAmbiguousOn`, conditional |
| M11 | counter does not advance | `WalletStepSpec` |
| M12 | budget check off by one | `WalletStepSpec` |
| M13 | no confirmation | `WalletStepSpec` |
| M14 | routing bypass | `RoutingGateSpec` |
| M15 | symmetric lane order | `ComboHashLaneSpec` |
| M16 | one-time verifier skips the digit-sum check | `WotsDigitSpec`, conditional |
| E1 | public key frame echoes the seed | `EmissionSpec` |
| E2 | refusal carries the PRF secret in a signature frame | `EmissionSpec` |
| E3 | fault path dumps the scratch buffer in a status frame | `EmissionSpec` |
| E4 | step does not wipe the scratch buffer | `EmissionSpec` |

"Conditional" means the refutation is `hyp → ¬ Spec mutant`. M8 and M10 take `CollisionFreeOn` of
two intent encodings (the hypothesis of the clause itself). M16 takes the fact that the zero
counter's digits do not sum to 340 on the zero inputs, which a `#guard` checks by evaluation. The
kernel cannot discharge these by itself: evaluating Keccak in the kernel exceeds its recursion depth.

Reachability witnesses (`okWitness_*`) show the clauses are not vacuous: a signed step, each refusal,
two signatures with counters 1 and 2, a crash that consumes counter 1, admitted intents, each
emitted frame kind, the wipe.

## Kernel gate

```sh
export PATH=/nix/store/66125c49ilgl107zdyh46vq929j9pk96-lean4-bin-4.35.0/bin:$PATH
lake build                                # 22 jobs, exit 0
python3 scripts/axiom_audit.py --check    # 120 theorems, axioms within {propext, Quot.sound}
```

- 0 `sorry`, 0 `native_decide`, 0 `Classical.choice`. Getting there needed local proofs of two core
  lemmas that carry `Classical.choice` in Lean 4.35 (`Nat.mod_mul`, `Nat.div_lt_of_lt_mul`), the
  exclusion of three core simp lemmas (`Nat.left_eq_add`, `Nat.add_eq_left`, `Nat.right_eq_add`),
  and `decide (M = root)` instead of `M == root` in `verify` (the `BEq` of `List UInt8` carries it).
- Negative control of the gate: a temporary `theorem neg_sorry : 1 = 2 := sorry` and a theorem
  using `Nat.left_eq_add` make the script report `sorryAx` and `Classical.choice` and exit 1.
- `turbo-lean audit-spec Spec.lean Spec/Wallet.lean Spec/Emission.lean`: 82 audited, 82 tight,
  0 vacuous, 0 trivial, 0 shadowed, 0 stubs, 8 style warnings (seven lines with three `;` separators
  in `Spec/Bytes.lean`, one droppable hypothesis on a private helper). Receipt:
  `receipts/host/audit-spec.json`.
- `turbo-lean spec-card --public-only`: 77 cards, all `UNCHECKED_ASSUMPTIONS` at tier
  `source_syntactic` (the tool does not elaborate statements). Receipt: `receipts/host/spec-card.md`.

## Host evidence the contract is about the right object

- `receipts/host/keccak-kat.md`: Keccak-256 and SHAKE256, 24 Lean guards, 43 of 43 Python checks.
- `receipts/host/scheme-kat.md`: the port reproduces the pinned public key and 5,646-byte signature
  byte for byte (31 of 31 native checks) and `evm/sphincs.py` agrees on 16 of 16 cross-checks.
- `Tests/SelfTest.lean`: the self-test passes on the host, and failing any one of its 5 checks
  drops the flag to 0.

## Limits of the claim (reviewers: please check these are stated, not hidden)

1. **Secret non-revelation is relative to the reply.** `EmissionSpec` says frames depend on the
   public key and on the reply to the host, not on the seed, PRF secret or scratch. A signature in
   a reply is computed from the secret by design; how much it reveals is the cryptographic
   question, answered by the upstream SUF-CMA theorem in its model, not by this development.
2. **The upstream theorem is not re-proved.** The port agrees with upstream definition by definition
   (same names and bodies, `Perm` fixed to Keccak-f[1600]) and on the pinned vectors.
3. **The device model is abstract.** `Device`, `Frame` and `deviceStep` model the firmware; the
   firmware itself (Lean lowered to RV32, the C HAL, the compiler) is trusted, and the refinement
   from firmware to this model is a Q2/Q3 obligation not met yet.
4. **Collision freedom is an assumption on a finite footprint**, never a global theorem.
5. **Out of scope**: power, EM and timing side channels; fault injection; on-chain verification
   and gas (no Solidity in this design).
6. **Board**: `KAX62A` was not attached during this gate; no device evidence is claimed in Q1.

## Questions for the reviewers

1. Is each clause adequate for its PLAN item, and are the clauses logically independent?
2. Are there realistic implementation errors a clause should exclude but does not?
3. Is `EmissionSpec` the right shape for "the seed and every PRF output stay inside", given limit 1?
4. Does `WalletStepSpec` cover reset after reservation, retry, exhaustion and rollback?
5. Are the conditional refutations (M8, M10, M16) acceptable as stated?
