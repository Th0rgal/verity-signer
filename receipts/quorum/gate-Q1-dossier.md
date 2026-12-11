# Gate Q1 dossier: the contract of the signer at the pinned revision

Round 3. Round 1 (pin `70115b8`) was blocked by both reviewers: Astra F1 to F10, Fable B1, B2,
F1 to F17, D1 to D7. Round 2 (pin `492528d`) passed with one seat and was then blocked by the
other seat on three new findings (R2-A1 to R2-A3). The tables at the end map every finding to its
fix or to a stated limit.

## Pins

| Item | Value |
|---|---|
| Repository | `Th0rgal/leankey`, commit `492528d31f6f1e47913bbebf92cf6146dd5040a3` (signed), clean tree |
| Upstream | `ethereum/lean-sphincs` at `86b9b9b59cb34ffb167fa28fb883d322c7a8bb67`, vendored in `refs/lean-sphincs/` with `SHA256SUMS` |
| Lean | 4.36.0 (`lean-toolchain`) |
| Gate text | `PLAN.md`, section Q1; rules in `AGENTS.md` |

## Covered files

| File | LOC | Role |
|---|---|---|
| `LeanKey/Params.lean`, `Keccak.lean` | 105, 127 | parameters, addresses, `th`, `chunks`; the hash layer |
| `LeanKey/Wots.lean`, `Fors.lean`, `Scheme.lean` | 80, 41, 129 | the port of `formal/Scheme/Spec.lean` |
| `LeanKey/SelfTest.lean` | 44 | power-on self-test of the new design |
| `Spec/Bytes.lean`, `Spec/Signer.lean` | 313, 326 | length and encoding lemmas |
| `Spec/Correct.lean`, `Spec/Correct/*.lean` | 125 + 556 | functional correctness: `verify_sign` |
| `Spec.lean` | 262 | layout, address, signer pair, WOTS+C digits, intent mapping, lane order |
| `Spec/Wallet.lean` | 266 | two-phase budget, routing gate, display, intent step |
| `Spec/Lifecycle.lean` | 186 | provisioning, resets, whole lives |
| `Spec/Emission.lean` | 179 | what may leave the device, per step and per trace |
| `Tests/Mutants.lean`, `MutantsWallet.lean`, `MutantsEmission.lean` | 292, 183, 120 | witnesses and refutations |
| `Tests/SelfTest.lean`, `Tests/AxiomAudit.lean`, `scripts/axiom_audit.py` | | self-test guards, generated axiom audit, the gate |

Every Lean module is at most 350 lines. `LeanKey/BootSelfTest.lean` is the self-test of the
previous scheme. It is kept only because `scripts/build_rv32.sh` still builds it for the board
bring-up image, and it is outside this gate. The new self-test does not yet lower to RV32
(`receipts/host/lowering-probe.md`). That is a Q2 item, and no claim is made here that it runs on
the target.

## Clauses and their theorems

| PLAN Q1 item | Clause | Theorem |
|---|---|---|
| 18-byte nodes, 36-byte key and message, 5,646-byte layout | `sig_layout`, `sig_offsets` | `decide` |
| Profiles: standard `b = 10`, limit 340,000; automated `b = 18`, limit 32,610,000 | `profile_standard`, `profile_automated` | `decide` |
| 22-byte big-endian typed address | `AddressSpec`: length 22, and each field is read back from its exact byte range (layer byte 0, tree 1 to 8, type 9, key pair 10 to 13, words 14 to 17 and 18 to 21), big-endian | `address_spec`, `address_injective` |
| Signer pair | `SignerSpec`: lengths; a well-formed key behind each public key; **every signature of a `keygen` key verifies under its public key** | `signer_spec` (uses `Correct.verify_sign`) |
| WOTS+C digit validity | `WotsDigitSpec`: a one-time key is recovered only when the digits sum to 340 (`digits_lt` gives `< 16` by construction) | `wots_digit_spec` |
| Mapping into 36 bytes | `MappingSpec`: length 36; chain id read back from bytes 0 to 3; injective under `CollisionFreeOn` of the footprint | `mapping_spec`, `appMessage_ne_of_chainId` |
| Confirmation bound to the bytes and their meaning | `DisplayFaithful` (the display determines the intent, with no hash assumption); `IntentStepSpec` (a signature needs an admitted intent, the user's accept on its display, and signs its `appMessage`); `WalletStepSpec` (a signature needs `approved = some message`) | `shown_faithful`, `intentStep_spec`, `walletStep_spec` |
| Approval comes from the device, not the host | `RoutingGateSpec`: the parser yields only the message; the approval is a separate device input | `routing_gate_spec` |
| Atomic budget reservation, exact update | `WalletStepSpec`: refusals leave the state unchanged; a signature carries counter `budget + 1` and moves exactly one unit to `used`; a failed signer moves exactly one unit to `reserved` | `walletStep_spec`, `walletStep_frame` |
| Reset after reservation, provisioning once | `LifecycleSpec`: a reset after an admitted reservation consumes it and answers nothing; provisioning sets a fresh budget only on an unprovisioned wallet | `lifecycle_spec`, `reserve_reserved` |
| Counters never reused over a life | `LifeSpec`: profile fixed, budget monotone and within the limit, every signature's counter in `(start, end]`, counters strictly increasing | `life_spec` |
| What may leave the device | `EmissionSpec`: every frame is `Admissible` (public key of the device key; a signature by the device key on bytes the user approved, under counter `budget + 1`; that counter; status codes 1 to 5; the true self-test flag); frames depend only on the wallet, the public key and the signing function; each step keeps seed and profile and wipes scratch | `emission_spec` |
| Over whole traces | `Leakable d₀`: only `d₀`'s public key, signatures of `d₀`'s key, and public data | `trace_leakable`, `deviceStep_leakable` |
| Hardware lane order | `ComboHashLaneSpec` | `comboHash_lane_spec` |

The device key is `keygen seed wallet.profile.b`. The profile is fixed at provisioning and never
changes (`walletStep_frame`, `emission_spec` clause 3). So the public key, the profile, the pruning
exponent and the budget all belong to one key.

## Mutants (kernel-checked)

| Id | Mutant | Refutes |
|---|---|---|
| M1 | address drops the type byte | `AddressSpec` |
| M17 | address writes its fields in reverse order (still injective) | `AddressSpec` |
| M2 | keygen returns an empty key | `SignerSpec` |
| M3 | signer returns the seed | `SignerSpec` |
| M3b | signer returns the seed padded to `SIG` bytes | `SignerSpec` correctness clause, conditional (below) |
| M4 | signer ignores the message length | `SignerSpec` |
| M5 | verifier accepts everything | `SignerSpec` |
| M6 | signed bytes carry a fixed chain id | `MappingSpec` clause 2 |
| M7 | wallet signs the raw intent | `MappingSpec` clause 1 |
| M8 | signed bytes drop the calldata | `MappingSpec` clause 3 (Keccak by `decide +kernel`) |
| M9, M10 | display drops the chain id, the calldata | `DisplayNonAmbiguousOn` (M10 by `decide +kernel`) |
| M21 | display shows only the 36 signed bytes | `DisplayFaithful` |
| M22 | intent step admits every chain id (`1 + 2^32` signs the bytes of chain 1) | `IntentStepSpec` |
| M23 | intent step ignores the user's answer | `IntentStepSpec` |
| M11, M12, M13 | counter does not advance; budget check off by one; no approval | `WalletStepSpec` |
| M18 | approval of other bytes accepted | `WalletStepSpec` |
| M19 | a signature burns two units | `WalletStepSpec` |
| M14 | routing bypass | `RoutingGateSpec` |
| M20 | approval taken from the host frame | `RoutingGateSpec` |
| M15 | symmetric lane order | `ComboHashLaneSpec` |
| M16 | one-time verifier skips the digit-sum check | `WotsDigitSpec` (by `decide +kernel`) |
| E1 | public key frame echoes the seed | `EmissionSpec` clause 1 |
| E2 | boot answer carries the seed in a status code | `EmissionSpec` clause 1 |
| E3 | step leaves the seed in scratch | `EmissionSpec` clause 3 |
| E4 | step replaces the seed | `EmissionSpec` clause 3 |
| E6 | legal status codes chosen by the scratch contents | `EmissionSpec` clause 2 |
| L1 | reset gives its reservation back | `LifecycleSpec` |
| L2 | second provisioning resets the budget | `LifecycleSpec` |

M3b is the only conditional refutation. It takes `verify (keygen seed 0).1 msg (seed ++ 0…) =
false` as a hypothesis, and a native `#guard` in the same file checks that hypothesis by evaluation.
The kernel cannot evaluate `keygen` plus `verify` in practice: `decide +kernel` ran 25 minutes and
timed out. The clause it refutes is proved unconditionally for the real signer (`verify_sign`).

Reachability witnesses (`okWitness_*`) show the clauses are not vacuous: a signed step, each
refusal, a swapped approval refused, two signatures with counters 1 and 2, a crash and a reset that
consume counter 1, admitted intents, the refusal of chain `1 + 2^32`, each frame kind, the wipe.

## Kernel gate

```sh
export PATH=/nix/store/ii1cm2q910692v4gdnz30h8n9h4afs5y-lean4-bin-4.36.0/bin:$PATH
lake build                                # 56 jobs, exit 0
python3 scripts/axiom_audit.py --check    # 180 theorems, axioms within {propext, Quot.sound}
```

- The gate covers `Spec/Correct*`, `Spec/Lifecycle.lean` and `Tests/MutantsWallet.lean`.
- 0 `sorry`, 0 `native_decide`, 0 `Classical.choice`. Lemmas that carry `Classical.choice` are
  avoided or excluded from `simp` (`Nat.mod_mul`, `Nat.div_lt_of_lt_mul`, `Nat.left_eq_add`,
  `Nat.add_eq_left`, `Nat.right_eq_add`, `if_pos`). `verify` uses `decide (M = root)`.
- Negative control: a `sorry` theorem and one using `Nat.left_eq_add` make the script exit 1 with
  `sorryAx` and `Classical.choice`. It caught three regressions during this round.
- `turbo-lean audit-spec` on the 12 `Spec` files reports 129 specs with 0 vacuous, 0 trivial, 0
  shadowed and 0 stubs. Receipt: `receipts/host/audit-spec.json`. Every assessment in it is the
  tool's syntactic heuristic (`heuristic_unverified`), not a proof of tightness. Tightness is
  argued by the mutants above, not by this tool.

## Host evidence that the contract is about the right object

- `receipts/host/keccak-kat.md`: 24 Lean guards and 43 Python checks.
- `receipts/host/scheme-kat.md`: the port reproduces the pinned public key and the 5,646-byte
  signature byte for byte (31 of 31 native checks). `evm/sphincs.py` agrees on 15 of 15
  cross-checks, plus the `native-run` check that exists only with `--bin`.

## Port against upstream

- 57 scheme definitions are shared with upstream. `Perm` and `scheme` are not ported. All bodies
  match after removing the oracle monad, except these three:
  - `verify` ends with `decide (M = root)`.
  - `forsSign` lifts its fold body into a local `step`.
  - `chunks` reimplements Batteries `toChunks`. There is no equivalence proof; it agrees on the
    sizes the scheme uses (stated in its docstring).
- Hash layer: 13 definitions match upstream. `rateBytes` and `shake256` are rewritten over lists.
  Agreement for these rests on the KATs.
- The seed's 32-byte type and `Vector UInt8 MSG_LEN` typing from upstream `scheme` are not carried.
  The wallet checks the message length (`rejectedBadMessage`).

## Limits of the claim

1. **Declassification policy.** PLAN says "every PRF output stays inside". Read literally, that
   cannot hold: by design, signatures carry FORS secret leaves and WOTS chain values that are SHAKE
   outputs. The proved property is the declassification policy of `Leakable`:
   - The only seed-derived bytes that leave are the public key and outputs of `sign` under the
     device key.
   - Each such output is on bytes the user approved, under a fresh counter value (`Admissible`,
     `life_spec`).
   - All other frames are functions of public state.
   What a signature reveals is the cryptographic question, answered by the upstream SUF-CMA theorem
   within its model.
2. **The upstream security theorem is not re-proved.** Functional correctness (`verify_sign`) is
   proved here; unforgeability is not.
3. **The device model is abstract.** `Device`, `Frame`, `deviceStep`, `eventStep` model the
   firmware. Refinement from the firmware to this model is a Q2/Q3 obligation and is not met yet.
   Wipe ordering is modelled at step granularity: the state after a step has an empty scratch, and
   frames do not depend on scratch. Instruction-level ordering is part of that refinement.
4. **Durable storage.** The model assumes the store returns the last value written, with no
   rollback to an older flash image. This is in the trusted base. Resets between the two phases are
   modelled (`Event.reset`).
5. **Collision freedom** is an assumption on a finite footprint, never a global theorem.
6. **Out of scope:** power, EM and timing side channels; fault injection; on-chain verification.
7. **Board:** `KAX62A` was not attached; Q1 claims no device evidence.

## Round 1 findings and their disposition

| Finding | Disposition |
|---|---|
| Astra F1, Fable B1 | `Request.approved : Option Bytes`; signature requires `approved = some message`; parser yields only the message (M18, M20); `IntentStepSpec` (M22, M23) |
| Astra F2, Fable F13 | `Spec.Lifecycle`: resets, provisioning, whole lives; `commit` is reachable only after `reserve` inside `walletStep` (L1, L2) |
| Astra F3, Fable B2 | the device key is `keygen seed profile.b`; profile invariant over steps and lives |
| Astra F4, F5, Fable F14, F15, F16 | `EmissionSpec` keeps seed and profile, ties status and counter frames, wipes scratch; `trace_leakable` (E1 to E6) |
| Astra F6, Fable F17 | limit 1 above |
| Astra F7, Fable F2, F3 | `SignerSpec` includes `verify_sign` (M3b) |
| Astra F8, Fable F1, F8, F9 | exact `ADRSc` layout (M17); redundant conjuncts removed |
| Astra F9, Fable F11 | exact budget update (M19) |
| Fable F6, F7 | `DisplayFaithful` (M21); admission in `IntentStepSpec` (M22) |
| Fable F4 | kept: `KeyWellFormed` is the hypothesis `verify_sign` needs; the observable consequence is the correctness clause |
| Fable F5 | `sig_offsets` covers the offsets; the slices in `verify` are tied by `verify_sign` |
| Fable F10 | `RoutingGateSpec` and `ComboHashLaneSpec` remain specs by construction; M14, M20, M15 show they exclude realistic faults |
| Fable F12 | removed with the old `run` theorems |
| Fable section 4 | M8, M10, M16 unconditional |
| Astra F10, Fable D1 to D7 | this dossier pinned at a clean commit; gate covers all `Spec` files; audit-spec described as heuristic; `BootSelfTest` scope stated; port differences listed; LOC recomputed; README rewritten |

## Round 2 findings (Astra, BLOCK) and their disposition

| Finding | Tier | Disposition |
|---|---|---|
| R2-A1: `EmissionSpec` admits a step that parks a secret bit in the wallet state and reports it on a later step (`AstraStateLeak`) | confirmed defect, kernel-checked | Clause 2 of `EmissionSpec` now also requires the next wallet state to depend only on the public view. New theorem `trace_noninterference` (and `deviceStep_noninterference`): two devices with the same wallet, public key and signing function send identical frames on every run of inputs. Mutant E7 (the reviewer's) is refuted. |
| R2-A2: PLAN's "every PRF output stays inside" contradicts FORS openings in the signature | confirmed defect in the requirement text, source-derived | PLAN Q1 now states the declassification policy explicitly: seed-derived bytes leave only inside the public key and `sign` of the device key on approved bytes, plus noninterference. Decision recorded here: the literal clause is unsatisfiable by any SPHINCS signer, so it is replaced, not weakened against a satisfiable alternative. |
| R2-A3: `SignerSpec` is met by a zero signer with a length-only verifier, and by an always-failing pair | confirmed defect, kernel-checked | `SignerSpec` now pins the three functions to the port of upstream `formal/Scheme/Spec.lean` (which itself is tied to upstream by the KATs and the Python cross-check). Mutant M24 (length-only verifier) is refuted, conditional on a `#guard` as for M3b. |
| R2-A4: rollback assumed | boundary warning | kept in the trusted base (limit 4). |
| R2-A5: `receipts/host/probe-main/K.lean` contains `sorry` | grey assumption, documentation | That file is a lowering probe outside the build roots and the audit; "0 sorry" applies to the build roots only. |

## Round 3: the round-2 fixes

| Item | Value |
|---|---|
| Code under review | `a532894` (the round-2 fixes), unchanged since |
| What changed since round 2 | `Spec/Emission.lean` (clause 2 constrains the next wallet state, `trace_noninterference`, `deviceStep_noninterference`), `Spec.lean` (`SignerSpec` pins `keygen`, `sign`, `verify` to the port), `PLAN.md` (declassification policy), `Tests/MutantsEmission.lean` (E7), `Tests/Mutants.lean` (M24) |
| Theorem inventory | 292 theorems at `a532894`, all within {`propext`, `Quot.sound`} (`python3 scripts/axiom_audit.py --check`) |
| Build | `timeout 2400 lake build`, 78 jobs, exit 0 |
| New mutants | E7 (a step parks a secret bit in the wallet state, `¬ EmissionSpec`), M24 (length-only verifier, `¬ SignerSpec`, conditional on a `#guard` as M3b) |

Reviewers of round 3 are asked to check the three fixes against the files, to try to rebuild each
counterexample of round 2 against the new clauses, and to write mutants of their own against
`EmissionSpec`, `SignerSpec`, `LifecycleSpec` and `WalletStepSpec`.

## Questions for the reviewers

1. Is each clause adequate for its PLAN item, and are the clauses independent?
2. Are there realistic implementation errors a clause should exclude but does not?
3. Is `Leakable` an acceptable reading of the PRF clause of PLAN Q1, given limit 1?
4. Do `LifecycleSpec` and `LifeSpec` cover reset, retry, exhaustion and the rollback assumption?
5. Is M3b, conditional on a `#guard`, acceptable?
