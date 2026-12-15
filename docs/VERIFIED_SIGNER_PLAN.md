# Verified native Lean on Baochip KAX62A

Decision record and execution plan, 2026-12-13. Offline work active. This file does
not authorize a hardware session, a signing attempt or a provisioning change.

**Goal:** automatically validate the actual linked bytes of a freestanding
Lean program against its source semantics. Use LeanKey as the acceptance
workload, not as the architecture of the validator. A second program using a
supported feature must need no new handwritten machine-execution proof.

## What to read

Follow the [signer-first roadmap](SIGNER_FIRST_ROADMAP.md) for priorities.
The merged SW2 receipt closes the public demonstration. Do not repeat it.

Priority order, 2026-12-14: extend the reusable `RV32Permissions.run`
refinement into generated Sail effects first. Keep local linked absorption
and resident SCE validation active independently. The Keccak word results
now require both profiles to retire to the same registers. Extend the
coverage checker to actual compressed encodings and data memory before
claiming the combined image. For WOTS, compare the resident candidate to
full restaging under an explicit retention contract, then check hardware
ownership, failure cleanup and cycle accounting before adoption.

2026-12-15 integration: `lean-native` `276c54c` (PR #264, following PR #258 / #261) and signer
`55411f6` (PR #4) complete unified single-configuration C-enabled Sail
RV32IMAC refinement (`Bare.toSysConfig` over `signerCaptureConfig` and
`signerSealedConfig`, including 20 RV32C forms with `.rodata` `C.LW`, RV32M
`MUL`/`MULHU`, base control flow, Bare data memory, and `--full-fetch`
`LeanRV32D.Fetch` parity),
constructive degree-2 GF(2) ANF validation of the 24-round linked
`l_LeanKey_Fast_permute` (`1,244` instruction boundaries, `494,488` steps), continuous end-to-end randomizer
Keccak-256 execution and Sail lift (`randomizerKeccakE2ERun` and
`randomizerKeccakE2ERun_sail`, `0x10010 -> 0x15ef0`, `steps + 495,390` steps),
and the fast-SCE resident-state implementation (`64.83x` RV32 instruction
reduction, `6.19x` MMIO payload reduction, `FastSceEquiv.lean` 50-word/32-byte
equivalence, fail-closed fault zeroization, `0` heap, `432 B` max stack frame,
measured at **5.838771 s** on physical KAX62A silicon vs `11.528571 s` naive SCE
and **25.31 ms** for `live_fast.sh` ReRAM restore).
Replay with `bash ../lean-native/scripts/check_rv32_sail_unified.sh "$RV32D_MODEL" -- python3 -B scripts/check_signer_sail.py /path/to/chain.elf`,
`python3 -B scripts/check_randomizer_keccak_e2e.py /path/to/chain.elf`, and
`bash plugins/bao1x/offline/sce_fast_probe.sh && python3 -B plugins/bao1x/offline/test_sce_fast.py -v`.
See the [quorum receipt](../receipts/quorum/wave-sail-keccak-sce-quorum.md) for
the exact-head Gemini 4 Carbon + MiniMax-M4 review ledger.

2026-12-14 integration: use `lean-native` `be35201` and signer `53e0a70`
for the composed register-only Keccak replay in the verification ledger.
Cross-word theta now checks. Next connect loads, stores and loop state to
real permutation code and refine `Spec.Fast.Reply` to a bounded zero-heap
device gate. Preserve the pre-call public key and message independently
of candidate writes, verify before sealing, and prove that the transmitted
bytes cannot change after verification. Do not retain a second secret arena
to implement the logical snapshot. Do not infer firmware coverage from
isolated kernels.
`dbafb88` closes the successful signer frame and checked sealing at source
level. Use `Journal.finishFixed_exact` as the observable contract for the
bounded implementation, retaining `releaseFixed_refusal` for arbitrary
candidates. A pure expression referencing the pre-call buffer is not proof
that native code captures the snapshot before overwriting that buffer.
Keep `reply-kat` as the positive and negative host baseline when replacing
the list verifier. Repeat its full-size corruption and cleanup controls on
the bounded implementation before considering a firmware release gate.
`checkDigestFixed_iff` now binds the bounded verifier and wire comparison to
the original public inputs and candidate bytes. Preserve this equivalence
through deployment. `verifyFullF` now recomputes all 16 FORS openings,
checks the three serialized WOTS+C counters without signing retries and
climbs all Merkle paths. `verifyFull_exact` proves the Bool result for
arbitrary arenas, including refusal on nonzero status. `verifySeal_exact`
relates the entire post-verification sealed or refused buffer to that
decision. `completeCheckedF` composes admission, snapshot, signing,
preparation and sealing without calling the Boolean verifier separately.
`checked_provision.sh` now runs the combined software entry under Unicorn.
It models the permission change externally, not in the linked code. The
`--proof` replay checks the loaded entry guard and tail call at `795347b`.
With `a6f3fdb` it also proves stack allocation, saved-register readback
and non-frame preservation through `0x156aa`. `a639455` relates compiled
bounded-pair exits to `Journal.coherent` and rejection to source refusal.
`ad0bc7a` connects `recover`, length, press argument and remaining budget
to the compiled prefix. `bd82662` proves the early-exit comparison at
`0x1574a` under a readable pre-call message mapping and stack bound.
`f0cd9da` connects the readback branch to `Journal.acknowledge` through
`enters`. `67f945a` validates the combined two-source-range snapshot loop
from `0x15784` to `0x157d8`, before the first arena write. `captureRun`
uses the original request, not the unrolled standalone gather proof.
`cd5c012` connects denied admission to the fixed pointer decrement guard,
full arena fill, marker, register restoration and return in the combined
software ELF. This is not the later verification-failure path. `18a97a8`
validates the first 38 successful-path stores. The snapshot is preserved
for any subsequent successful run under the restricted write policy;
enforcement remains external. The context prefix changes only the flag and
offsets 536 through 572. `randomizerSource` identifies the next hash input
as 32 key, 18 seed, 42 frame and 36 message bytes. `461cf8b` connects
the first two fields and the remaining five scheme frame stores through
`0x15a80`. The staging block can read only arena offsets `[432,482)` and
write only `[573,578)` and `[700,750)`. The next block reuses register
constants for the frame and reads the original 36 message bytes. At
`0x15c54` the linked run with `b0f840f` has cleared the first 200 arena
bytes and preserved the full hash input. `hashWork_keccak` specifies the
18-byte source result for exactly this input. `2f279e0` follows resolved
branches with symbolic byte loads. `absorbRun` reaches the first lane body;
`selectLane` proves each data lane selects eight original bytes, while the
last lane selects zeros before padding. Source padding is `01`, six zero
bytes, `80`. The compiled lane updates, loop back edge, permutation and
output writes remain open.
The pure buffer proof does not establish physical aliasing, stack cleanup
or immutable transport.
`prepareVerify` now clears the returned arena outside the verification
inputs before hashing. `e152e26` establishes original-input binding at source
for a snapshot of seed, root and message in that order. `39fd408` implements
fixed 72-byte capture and proves agreement for any initial scratch contents.
Use the corrected, non-overlapping ELF mappings in the verification ledger.
Check disjointness at the ABI boundary, not just per-byte bounds: the shared
shim accepts either mapped object for offsets below 72. `5e870e3` proves
the exact partial write prefix on denial for the gather body. Do not infer
hardware trap handling or rollback. Extend this to the surrounding calls.
The compiled capture is unrolled. `24a37bc` validates its load/store body
using `lean-native` `d9da22f`. Next validate the pointer checks, return,
comparison and scrub, enforce capture before signer
writes and snapshot isolation on device, and keep verifier scratch disjoint
from the retained bytes. The separate RV32 replay
does not discharge the compiler obligation for generated fills and loops.
Prioritize FORS and WOTS public-key generation per the [host counts](../receipts/host/signature-cost.md).
Keep the [transaction candidate](TRANSACTION_TARGET.md) offline and separate
from both the public SW2 receipt and any decision to enable signing.
After the independent frame-hash replay (`8f3d10f`), the next offline
transaction gate is execution against pinned account prestate and a replay
attempt against poststate. Matching hashes alone do not prove authorization.

Review update: Carbon's earlier `07c3637` range audit correctly identified
that the wrapped offset test stopped before subtraction. The new witnesses
reach both remaining-space comparisons, distinguish altered length operands
by their next PC, and keep the original displaced-store test. `4a15f8b`
adds invalid-range permission and pointer outcomes. See the roadmap for
the expanded replay coverage. This is a response, not independent sign-off.

| Record | Purpose |
| --- | --- |
| [Project plan](../PLAN.md) and [charter](../AGENTS.md) | Scheme pin, profile, engineering rules and Q1 to Q4 review gates |
| [Verification roadmap](VERIFICATION_ROADMAP.md) | Living ledger of established and missing implications |
| [Silicon receipts](../receipts/silicon/README.md) | Public vectors, hardware timings, payload identities and limitations |
| [Host receipts](../receipts/host/provision.md) | Simulation, failure and reset evidence, not physical charging |
| [Upstream release](../verification/UpstreamRelease.lean) | Source theorem and oracle assumptions |
| `lean-native/docs/rv32-refinement-graph.md` in the sibling checkout | Compiler dependencies, theorem names and remaining boundaries |

## Human Spec Card

- **Sources:** ethereum/lean-sphincs `a6d1db60a25539857124079b45ddc0c08d9fca65`,
  LeanKey `9a79bae4d39b8462c16683da9de406e50d9e88b4`, lean-native
  `aef36c5482010638a4fc56f3020230a6d6f7ab6e` (PR #258, not assumed merged).
  Reconcile dirty files, active missions, PR heads and checkouts before editing.
  The reviewed verity-signer snapshot `6dea82f` shares selected files, not a
  demonstrated identical repository history. Do not fork the implementation.
- **Kernel-checked:** `LeanKey.Upstream.release_verified` concerns `completeDemo`
  under release and forward-oracle assumptions. The compiler stack separately
  checks selected linked scalar, branching, counted-loop, buffer and direct-call
  fragments. `RV32FoldBytes.source_correct` and `fold_failure` cover a read-only
  descending fold. `RV32WriteLoop.source_correct` covers separated dynamic
  copy and XOR. Flat adapters are not a Lean heap or the installed firmware ABI.
- **RTL-checked:** configuration and transfer-direction inspection at Baochip
  `750f0e844bfd0a1bb238aa40c99ee1949e3f7ed5`, not full RTL equivalence.
- **Silicon-checked:** the public `00..1f` benchmark produced an independently
  verified 5,646-byte signature. Software and SCE `signF` intervals were
  427.608172 s and 11.528571 s. The separate `80..9f` demo was provisioned once;
  restore, refusal and cancellation were observed. PR #5 (`b7dd5d2`) records
  SW2 success, independent verification and boot recovery.
- **Trust boundary:** source identity and elaboration, extraction and loading,
  ISA fidelity, boot, privileges, external effects, physical inputs, persistence,
  peripherals and cryptographic assumptions need distinct evidence. Track which
  boundary each change removes. Never count tests as proofs.

## Artifact identity and safety

| Artifact | Allowed claim |
| --- | --- |
| Software-only `layout.elf`, SHA-256 `32c56c704bd4bc2dff26d2b907eac83477302af864c4b821295cf49c305f0f5b` | Historical partial machine proofs and regression fixture. Never install. |
| Physical benchmark images | Timing and signature evidence only, no wallet authorization. |
| Combined SCE `live.elf`, SHA-256 `315d1eb8d290ff868320c51d02df4ee83542cde4c65d4251c741f02dcd1f312f` | Preserve payload `80f05427fadfee1bfefeb77aa757ef2a9a5d7c20bae63c81ba6fdfb9711a0d8b`. Selected journal helper validation only, not a machine proof of the signer. |
| Future release candidate | Assign new hashes. Bind exact ELF segments, payload, installed entry and evidence to the same build. No proof transfer by resemblance. |

One hardware steward only. Keep the known demo independent of research builds.
Do not send `P`, reprovision, alter access controls, introduce real secrets,
flash, reset, change storage or consume a ticket under this plan alone. Obtain
fresh, scoped authorization for physical work. Do not touch `lean-silicon`.
If the board or a reviewer is unavailable, continue independent offline work.

## Dependency graph and ownership

```text
lean-sphincs -> LeanKey reference -> optimized signer + policy + release
                                            | source contract
Lean definitions -> production compiler -> linked ELF -> exact loaded bytes
        |                                      |              |
        +---- automatic translation validation +----> RV32 execution
                                                         | ISA correspondence
storage + SW2 + SCE + USB + boot contracts --------------+----> device claim
```

Arrows are obligations, not assertions that the chain is complete. Keep the
compiler, LLVM, assembler and linker untrusted as semantic translators. Check
what they emit. Keep a separate inventory of any unvalidated transformation.

| Track | Owner and location | Deliverable and dependency |
| --- | --- | --- |
| Integration | Lead, both repos | Shared contracts, real compiler replay, review closure, upstream PRs, artifact manifest |
| Memory and control flow | Astra, lean-native | Dynamic writes, separation, joins, word operations, induction and bounds |
| ABI and machine | Astra, lean-native | Stack slots, spills, calls, relocation, loaded-image binding and RV32 Sail correspondence |
| Source and passes | Astra, lean-native | Fresh source binding, LNIR0 semantics and pass composition; coordinate with ingestion owners |
| Application | Astra, LeanKey | Reference refinements, limited disclosure, release gate, caching and algorithmic costs |
| Platform | Astra offline, lead on board, `plugins/bao1x/` | Peripheral contracts, timing, physical acceptance and recovery |
| Review | Independent read-only reviewers | Exact-head dossiers, counterexamples, corrections and re-review |

Use isolated worktrees, one writer per file, shared bounded build caches and
the existing compute budget. Prefer Codex `gpt-6.3-astra` for implementation.
Resolve Pi Carbon from the live catalog. If unavailable, record the gap and
queue review; distinguish any substitute. Preserve the charter's two-family
quorum for Q gates. Never count an implementer as an independent reviewer.
Keep the mission board current: owner, interface, dependencies, worktree,
head, replay evidence, open findings, blockers and PR status. Reconcile prior
workers before launching replacements. The lead owns integration and validation.

## Execution order and acceptance gates

### A. Preserve the completed demo and its evidence

- [ ] Reproduce the pinned public-vector host checks. Record the known-good
  firmware hashes, toolchain, board identity and boot state without changing them.
- [x] PR #5 records the SW2-authorized 5,646-byte capture for `a0..c3`, USB
  re-enumeration, retrieval, independent verification and boot recovery.
- [ ] Preserve the measurement limits: no continuous wall-clock interval or
  numerical counter delta was captured. `V` proves agreement only. Require
  separate authorization for any future physical measurement. Never auto-retry.
- [ ] Keep physical exhaustion, interruption and endurance claims open until
  separately justified. Use simulation for destructive scenarios by default.

### B. Close the next reusable compiler gap (start here offline)

- [ ] Reconcile PRs #243 to #258, pending nested-layout and stack work, and
  Carbon reviews of preheaders and folds. Retain nonempty, aligned, disjoint,
  nonwrapping sections, instruction widths, entry binding and depth metadata.
  Reproduce prior results before attributing a regression to new work.
- [ ] Compile independent variable-length byte copy and in-place XOR definitions
  with production lean-native. Inspect emitted IR and linked RV32 code before
  choosing a loop interface. Document the ABI, runtime helpers and unsupported
  shapes. Do not hand-select an unrelated instruction stream.
- [ ] Implement a common checked memory-writing loop invariant. Prove the
  processed prefix, unread suffix, outside-memory frame, input bounds, permitted
  aliasing, exact or bounded fuel, saved registers and first external return.
  State partial effects on denied access, not assumed rollback. Include zero,
  boundary, overlap, wrap, stale-pointer, wrong-store and wrong-branch cases.
- [ ] Accept both real workloads via the same automatic machinery. Include
  kernel refutations of semantically incorrect but decodable outputs, not just
  parser errors. Document the first unsupported production shape and extend it.

Target interface, not an established theorem:

```lean
theorem validate_correct (program : Program) (binary : Executable)
    (certificate : Certificate) (accepted : validate program binary certificate = true)
    (platform : PlatformAssumptions) :
    MachineRefines binary (semantics program)
```

The certificate may supply syntax, layout, invariants and checked derivations,
not the desired semantic conclusion. Exhibit actual successful compilations,
feasible initial states and independent failure cases. Name the source language
precisely. LNIR0-only results are not Lean-source results.

### C. Establish timing and protect release (parallel with B)

- [ ] Reproduce the cost count on the pinned vector, then distinguish expected
  from observed counts. Instrument input staging, configuration, SCE service,
  output, FORS, WOTS, storage, verification and transport separately. Calibrate
  the clock, wraps, resets and observation overhead against host monotonic time.
  Use an observational profiler, not a privileged watchdog. Start offline.
- [ ] Implement a zero-heap verifier over the exact serialized reply and refine
  it to `LeanKey.verify`. Bind the retained public key, confirmed bytes, durable
  reservation and verified output to one request. Prevent changes between check
  and transmission. Reject invalid, stale or incomplete output without refunding
  an already consumed ticket. Test cleanup and refusal. Keep physical mux state
  separate from the software release decision. A shared SCE is not independent
  fault protection.
- [ ] Model counter increment followed by failed journal commit. Prove safety
  independently of recovery availability. Establish the endurance budget of
  journal pages separately from the 34 counter slots and 340,000-attempt limit.

### D. Optimize only against evidence

1. Prove shape-specific block construction for chain/leaf 58, parent 76,
   counter 62 and candidate 132 bytes. Check suffixes, word order, stale tails,
   shape changes, exclusive ownership, errors and cleanup. Read a digest prefix
   only when no later sponge state is needed. Retain the full software oracle.
2. Measure synchronous templates first. Add overlap only for independent work
   with explicit start, completion and error contracts. Preserve ordering checks.
3. Prove selected WOTS chain composition and streaming FORS frontier equivalence,
   including SHAKE stream position and authentication paths. Measure stack and
   scratch including temporaries, not just stored nodes.
4. Evaluate the 576 KiB public-leaf and 4 KiB canonical-counter cache only after
   measuring provisioning, storage layout, authentication and steady-state cost.
   Prove creation, key/profile binding, restore and corruption refusal as well as
   cached signing. A valid digit sum alone does not establish least-counter search.
5. Treat BIO workers as optional. Require one linked worker with measured code,
   data and stack fit, transfer-inclusive performance, distinct ISA semantics and
   deterministic least-match scheduling before scaling to multiple workers.

**Timing checks:** the captured vector accounts for 82,164 algorithmic
permutations, of which 79,265 use the four common lengths. At the *hypothetical*
11,652 clocks per permutation and 350 MHz, a sequential SCE needs at least
2.735 s for that work, 27.6 ms for 829 verification permutations and 601 s for
32,768 public leaves alone. Caching saves 18,192 on this vector if the stored
counter is checked once, versus about 19,350 in expectation. One remaining fusion
saves 345 more. None of these are measured service times. Sub-second signing is
a research target, not a release gate. Report distributions and regressions.

### E. Compose realistic cryptographic programs (primary research track)

At `475ccac`, build `lean-native` and run
`bash scripts/check_rv32_sail_words.sh /path/to/Lean_RV32D`
in lean-native with the model from `receipts/sail/README.md`. The strict
register relation interprets generated raw effects, not Sail's sequential
interpreter, whose dependency cone includes `Classical.choice`. Nine linked
word bodies now compose checked decoding with generated actions and source
results, including scheduled full-word PC preparation, commit and return.
`linked_return` assumes effect-free Zca lookup matching the compressed flag
and disabled Zicfilp. The generated lookup itself brings in `Classical.choice`
and `sys_enable_experimental_extensions`; it is not a proof premise.

`db824ca` checks each linked symbol against the ordered generated decoder
prefix through SUB, independently of any remaining decoder clauses.
`3e18fee` checks mapped fetch from the current PC on each iteration through
JALR. The `*_fetched` proofs cover arbitrary initial registers with aligned
masked links, arbitrary pending PC and every fixed mapping of the bytes.
All nine pass the strict axiom and executable-cone checks. This is a leaf
fixture, not the signer. See the roadmap for the decoder extension profile.
`29aa6f7` adds `*_live` witnesses and a shared local memory contract.
For fixed masks, executable bytes cannot be ordinary writable data. Local
fetch can now read current memory at each step instead of assuming that
its code map stays constant. The generated-action runner still uses the
initial view. All nine linked proofs passed the strict replay; the build
and lint passed. Astra reviewed through `3e18fee`. Its toolchain finding is
addressed and `5ba89f3` checks all four absent or writable byte positions.
Carbon also replayed `3e18fee`. `2df3fea` pins both source trees and checks
the wrong-register mutant through fetched execution. `65627b1` checks
alignment and the generated compressed discriminator at every word.
`f4192e1` and `44123ed` connect generated `read_ram` to all nine functions
through a local responder and word or split-halfword scheduling. Three
closed extension queries now match the pinned model by kernel reduction.
`bffde55` restricts byte correspondence to the actual instruction windows,
including the return. The 691-job build, lint and strict RAM replay passed.
Astra independently replayed `bffde55` and substitute Carbon `44123ed`.
`3831119` uses generated read flags and checks the reduced MMIO selector
against the pinned model. The replay builds the model and library in scratch
storage. Pi had no available models; both Astra and substitute Antigravity
Carbon independently replayed `3831119`.
`d5cb5b9` connects routing to all nine linked fixtures, requiring no device
overlap or physical wrap and disabled HTIF. `0759fde` checks the physical
split plan separately for aligned reads. Both reviewers replayed `0759fde`.
`98149e1` runs the plan on each physical request. `0c8b900` then checks
the generated first-entry PMP path on all nine linked functions, with a
4 KiB executable page and an explicit identity-map witness. The same bytes
are refused when the snapshot lacks execute permission. Astra and
substitute Antigravity Carbon independently replayed `0c8b900`.
`7028d80` derives the split policy from the generated PMA register read
on both schedules and proves the first-entry PMP fault priority separately.
Astra and substitute Antigravity Carbon replayed `7028d80`. `d0d39dc`
connects the actual `checked_mem_read` loop for single-chunk aligned
fetches. `76c2955` carries the same nine symbols through plain `mem_read`
with any MMIO handler. `f1c5d37` gives each symbol a Bare identity-map
witness through `fetch_bytes`, including the ordered privilege, translation
and memory responses. The default reference is the pinned declaration,
not the full Fetch module. `475ccac` binds start and granule addresses to
actual outer PC reads, derives the schedule from Zca and Ziccif and checks
each linked word through return. The replugged functions also passed a
direct comparison with the full imported Fetch module. Next unify the C
profile and compose these independent fetch traces with the execution
proof. These are fixture results, not a proof of the installed platform
configuration or the deployed signer.

- [ ] Extend B to typed word operations, constants, joins, argument reshuffling,
  stack separation, spills and reloads, direct calls and checked resource bounds.
- [ ] Validate the signer's Keccak and SHAKE paths directly. Prove word and
  interleaved representations against reference lanes before validating emitted
  bytes. Compare SRAM placement and unrolling only with fresh layout evidence.
- [ ] Extend the same machinery to optimized signing, authorization, storage and
  release. Generalize missing features upstream rather than adding per-PC proofs.
  Specify hardware effects in LeanKey using generic external-call rules.
- [ ] Connect symbol checking to linked segments, relocation, startup, runtime,
  entry mappings and delivered payload. Establish RV32 correspondence with
  authoritative ISA semantics for exercised instructions, including compressed
  encodings and exceptions. Record all uncovered instructions and assumptions.

### F. Final acceptance and separate production work

- [ ] Compose source correctness, translation validation and platform refinement
  for one identified release artifact. Publish clean-build instructions, pinned
  dependencies, hashes, proof audit, mutation results, architecture diagram,
  physical evidence and measured benchmarks. Rebuild independently.
- [ ] Obtain two independent model-family reviews of the exact candidate and
  claims. Resolve material findings and re-review changes. An unavailable review
  or a missing machine-code link prevents completion, not unrelated work.
- [ ] Maintain a separate production backlog: privilege and DMA isolation,
  authenticated boot and recovery, entropy and lifecycle qualification, trusted
  rendering bound to signed bytes, fault and timing analyses. Do not enable real
  key enrollment, deprecated key slots or irreversible configuration. Optical
  transport and a heterogeneous cluster are not prerequisites for the public demo.

## Checks and reporting

**2026-12-13 integration checkpoint.** Upstream signer `6dea82f` adds branding
and documentation to `9a79bae`. Use a clean worktree for delivery and retain
the original dirty checkout. The local live ELF and payload hashes matched
the table. No new board state was observed. Eighteen simulated transport tests
and three boot-discovery tests passed. The Python cost replay reproduced the
captured bytes and rejected the wrong message. See the [cost receipt](../receipts/host/signature-cost.md).

Compiler PR #258 at `41a03d72559bc12da2d9f69f3bd56baae6c965c9` includes
`aa8dc06` (nested section shape, entry and exact spill byte permissions) and
the RV32M LTO fix. The fold replay now covers sum, reversed operands, XOR and
multiplication at eight entries. `f688674` reduces mapping requirements to
the read prefix and projects fold failure. At `d279ff2`, all four dynamic
copy and XOR entries in ELF `d84032e91bc7acd9cc57f22cee10eac8c61c1c921986b5275329b8bd6e252adf`
have loaded execution proofs for all in-bounds counts and disjoint represented
buffers. The replay rejected 56 mutations. A semantic refutation distinguishes
copy from XOR at the last RV32 address. `bbe109f` screens executable replay
dependencies, including a partial helper hidden behind an opaque declaration.
`47647e1` proves exact permission failure and intermediate writes. A two-byte
XOR can change byte 1 before denial at byte 0. No trap or rollback guarantee
follows. `caf52c1` separates the expected operation and budget from decoding,
pins the whole test ELF and demonstrates inconsistent results for overlapping
views of one memory. `9bbe025` enforces nested caller extents and refutes a
modified outer result at the public contract.

At `4b5090f`, `Placed.prefix_execution` proves the unsliced source result on
disjoint count-byte mappings, including a one-byte write at `0xffffffff`.
The six-entry test ELF `a7d68f30975e962fb3c2dfc3473a644056e5a80d701f1705a6c546647b2c4521`
adds commuted source XOR and relocates copy. All six entries replayed and
100 instruction mutations were rejected. Reversed machine XOR is a separate
synthetic fixture. Loop dispatch now handles nested wrappers and fixed helper
arguments against existing images. These are not new deployed symbols.

Astra independently replayed `caf52c1` and confirmed the overlap and digest
fixes. Its remaining `partial_xor` choice dependency was removed; registered
dynamic write roots now enforce the two-axiom and executable dependency checks.
Carbon closed the fold findings at `f688674`. Pi returned no models;
Antigravity Carbon is a substitute, not final quorum. Open: exact-head review,
inlined runtime and device ABI correspondence.

`75619d3` proves whole-array updates for the interior-pointer loops on two
disjoint views of a single allocation. `aef36c5` separately validates the
standalone checked `uget` and `uset` helpers from `plugins/bao1x/offline/arena.c`
(SHA-256 `c151571fc1154270d3e4adf8258621b5648eaeb094dcd29407d21f32831eef12`).
Run `python3 -B scripts/check_arena_runtime.py` from this checkout with
`lean-native` as a sibling. Clang/LLD 18 links a test image with code at
`0x20000` and an absolute arena symbol at `0x61000000`, SHA-256
`875ecf03d7b416f9691d0694e46219876aa427c09d2bb036f9d2e8a6b3734e9c`.
This is not a bootable image, a physical address attestation or the live ELF.
Both helpers refine Lean byte-array access given the stated register encoding,
allocation and access permissions. Rejection reaches the final instruction
without changing memory, not a proof of exception handling. The replay rejects
120 mutations (bit zero at every byte plus bit 20 of each word) and refutes a high-word omission at the public
contract. The caller, inlining, code loading and platform still need proofs.
Carbon closed the direct and nested call findings at `9bbe025`, not this gate.

Run `python3 -B scripts/check_arena_lookup.py` with sibling lean-native
`898b2b9` for the checked inlined read, write and ascending copy. This rebuilds `LeanKey.Fast.Work`
through `emit-llvm`, links the real arena runtime with LLVM 18 for RV32IMAC
and pins test ELF `53d723ec33a487398220647bee21b9176a5067627d5067a37080596fdc32e07f`.
`LeanKey.CheckedLookup.linked_load`
uses `RV32ArenaGuard.lookup_correct` for every UInt32 offset, including
zero fallback without data permissions. `linked_store` uses `update_correct`
to prove the requested byte update or the write of one to byte 646, with
all other bytes unchanged. The replay rejects 96 single-bit mutations and
proves that changing the compact fallback returns one rather than zero at
offset 65536 and that redirecting the flag writes byte 647 instead. All four
roots use only `propext` and `Quot.sound`.
Independent review is pending. The separate link, symbol extraction, loaded
mapping, ABI entry state and ISA model do not attest the installed image.
`copy_source` instantiates `RV32ForwardBytes.Kernel.forward_represents` for
the actual `Fast.copyLoop`, including overlapping ranges, arbitrary entry
index and zero iterations, when both range ends fit the allocation. It relates
the source to sequential flat memory, not to the loop instructions. The
overlap witness distinguishes this from copying the original snapshot.
`LeanKey.CheckedLookup.linked_copy` now applies `RV32ForwardBytes.Kernel.loaded_entry`
to the entire 206-byte `l_LeanKey_Fast_copyLoop` symbol. Under the bounded
range and visited-byte permission requirements, execution from ABI entry
establishes the shifted cursor, handles zero or one remaining byte, and
returns the represented source result and exact sequential memory. The
replay rejects 144 one-bit mutations and accepts 62 in regions skipped under
these premises. It also executes an overlapping three-byte copy and refutes
a wrong first-store operand. Strict axiom and executable-cone checks pass.
Run `python3 -B scripts/check_arena_copy.py` with lean-native `07c3637` for
the distinct outer `Fast.copy` link, SHA-256
`a716f0de6880545d190b45e4c846171f2f7e3176d828ab601c79ceecd640bee6`.
`LeanKey.CheckedRange.linked_reject` and `linked_empty` cover every invalid
range and every valid empty range respectively. Rejection needs the writable
flag at offset 646 and sets it to one without other memory changes. Empty
success requires no data access. Both return to the masked link. The replay
rejects 52 single-bit mutations and executes a wrapped-addition counterexample
with an altered store. Strict kernel and cone checks pass; reviews pending.
With `f645701`, the same replay also checks `linked_pair` against the
inlined two-cursor body using the same induction as the previous Work link.
It rejects 36 body mutations and proves 11 instructions per remaining byte,
given a cursor at the loop header. At `51b33d5`, `Kernel.loaded_pair_entry`
derives the cursor and proves both nonempty returns. `LeanKey.CheckedRange.linked_all`
now connects `Fast.copy` on all UInt32 arguments to this single test link.
It requires the represented arena, ABI pointer, loaded instruction mapping
and only the applicable permissions: visited reads and writes for valid
ranges or the flag write otherwise. It specifies exact sequential memory,
including overlap, and the masked return. The replay rejects 164 bit-zero
mutations in executed regions and kernel-checks a three-byte overlapping
copy. Other bytes are pinned by the digest, not claimed executed. The
two Work links share source equations in `verification/ArenaSource.lean.in`.
At `7a94031`, the same replay checks `linked_pair_failure` under a paired
body cursor and `no_rollback` for denial of the second overlapping write.
At `cd9f572`, `linked_entry_failure` and the revised `no_rollback` start
at ABI entry. On this loaded `Fast.copy` fixture, bounded positive-length
copies with the ABI pointer fail at their return budget iff an indexed
read or write is denied. The generic proof identifies the first denied
operation including the peeled byte, preserving the exact earlier writes.
Replay passed with 164 rejected mutations and 74 accepted off-path flips.
The audit admits only `propext` and `Quot.sound` for these roots. Independent
review remains pending. At `a7254ce`, `loaded_pair_failure_frame` derives
the stopped state and outside-destination frame without a supplied fault
index. `linked_denied_flag` specializes it to separated copies. Failure
in the local permission model is not a platform trap or a flag write.
Run `python3 -B scripts/check_arena_word.py` with `046ff83`. The generic
`RV32CheckedStores.Kernel.stream_represents` handles arbitrary sequences of
checked stores. `LeanKey.CheckedWord.source` specializes it to `Fast.put32`
for all offsets and words. This operation is not atomic. An invalid byte
sets the flag but does not stop later writes, and offsets wrap as UInt32.
The separate ELF `d4905392594c1892cc41c8c53531134fc1016efd087851c97090abf0a6155dbd`
has three kernel-reduced execution witnesses at offsets 723, 65534 and
0xffffffff. At `6c0e19f`, `LeanKey.CheckedWord.linked_word` also proves the
loaded execution for all words and offsets under the ABI pointer, represented
arena and resolved-target permissions. `RV32StoreTrace.Quad.loaded` checks
all 16 outcomes, recovers the ordered writes and preserves non-temporaries.
Code backing is preserved if established initially. The replay rejects 17
mutations, including an altered shift whose wrong output is kernel-checked.
The upstream `--packet --mutations` suite reuses the scanner on unrelated
two-field encoders, rejecting 12 mutations. Neither ELF is the live signer.
At `e4b05f7`, `python3 -B scripts/check_rv32_pair_arena.py` in lean-native
rebuilds independent `USize` copy and XOR kernels. The source proof now
allows arbitrary overlap under sequential descending semantics. Separate
machine proofs check both paired index windows of all four linked entries
and reject 136 targeted mutations. At `b1713a8`, prologue and return checks
raise that total to 160. Zero count returns in three steps. Valid nonempty
entry reaches the first memory setup in 22 steps. At `ba7e899`,
`RV32PairIteration.linked` composes the byte operations, loop edges and
return with the source recurrence. Replay now checks all four ordinary
and reduced entries through return for every in-bounds count, with 228
targeted mutations and a separate XOR-to-OR counterexample. This test ELF
allocates its own arena and does not identify any live signer call site.
`f8f6f3a` validates curried `UInt32` leaves taking one through eight
arguments. Seven linked functions include SHA-256 choice, majority and
big sigma 1, plus Keccak word chi and parity. Replay with
`python3 -B scripts/check_rv32_crypto_words.py` in lean-native. These are
primitive operations, not a hash proof. Next: compose a round with memory,
test independent rotate/shift schedules and prove the lane representation.
`8e93cb1` adds width and first-exit control to standalone arena access.
For `Fast.copy`, require destination separation from marker 646 before
claiming sticky failure. `Spec.Fast.sign_marked` and `layer_checkpoints`
cover nonzero markers at signer, FORS continuation and layer entry in
the source semantics, including actual retry loops and the checked refusal
wipe. `refute_seal_on_error` distinguishes wiping from refusing. Run
`lake build` and `python3 -B scripts/axiom_audit.py --check` (531 audited
declarations). Next connect compiled caller footprints, including stores
and sponge writes, to the source checkpoints before release acceptance.
No arbitrary fault-injection or deployed artifact claim follows. The
standalone helper review led to `91b0976`: valid-input permission failure
is characterized exactly, distinct from guard rejection. The runtime replay
now checks a represented 65,536-byte array at its final byte, a denied store
and both high-word omission counterexamples. The absolute arena symbol is
not allocated ELF storage. Width, first-exit and code-backing review remain
open for these helpers. No trap behavior is inferred from model failure.
No proof here covers the firmware's own link, loader or hardware behavior.

From the sibling `lean-native` checkout with pinned Lean and LLVM 18, the
following are offline baseline checks, not a complete firmware proof:

```sh
turbo-lean --no-daemon --no-telemetry build LeanNative.Semantics.RV32FoldBytes
lake build LeanNative.Proofs.AxiomAudit lean-native
.lake/build/bin/lean-native lint
python3 -B scripts/check_rv32_buffers.py --no-build --fold --mutations
python3 -B scripts/check_rv32_buffers.py --no-build --write-loop --mutations
python3 -B scripts/check_rv32_pair_arena.py
python3 -B scripts/check_rv32_buffers.py --no-build --xor --mutations
python3 -B scripts/check_rv32_calls.py --no-build --mutations
python3 -B scripts/check_rv32_calls.py --no-build --nested --mutations
```

At every milestone, record the exact generic theorem, real source and artifact,
newly automated program class, failures rejected, dependencies and axioms,
removed trust, remaining assumptions, review disposition, upstream status and
next bottleneck. Use turbo-lean for iteration, authoritative Lean for acceptance.
No `sorry`, `admit`, unsound axioms, circular premises, hidden semantic bridges,
weakened security properties or tests presented as proofs. Keep historical
receipts intact and put new evidence under new names.
