# Verity Signer: from confirmed transaction to verified firmware

Execution roadmap, 2026-12-14. Verity Signer is the embedded application.
The goal is to sign the intended Ethereum transaction using the pinned
`ethereum/lean-sphincs` scheme on Baochip KAX62A, prove what the deployed
program does, and reduce measured latency without changing the scheme.
`lean-native` is the means, not a second product milestone.

## What to read

| Record | Purpose |
| --- | --- |
| [Engineering charter](../AGENTS.md) and [scheme plan](../PLAN.md) | Architecture, pinned profile and independent review requirements |
| [Detailed execution plan](VERIFIED_SIGNER_PLAN.md) | Proof obligations, artifact identities, safety rules and commands |
| [Verification ledger](VERIFICATION_ROADMAP.md) | Existing proofs, exact revisions, limitations and open implications |
| [Silicon receipts](../receipts/silicon/README.md) | Physical evidence; read the SW2 entry at merge `b7dd5d2` if this checkout predates it |

Use this roadmap for priorities. Keep the detailed plan, ledger and durable
mission board synchronized. Preserve earlier evidence rather than rewriting
it to describe a newer binary. Do not start a standalone SHA-256 project.
Keep existing regression tests and SHA-256 artifact digests.

Priority update, 2026-12-15: `lean-native` `276c54c` (PR #264, following PR #258 / #261) and signer
`55411f6` (PR #4) unify C-enabled Sail RV32IMAC fetch and Bare data memory
under one hardware configuration (`Bare.toSysConfig` across `signerCaptureConfig`
and `signerSealedConfig`), covering 20 RV32C forms (17 base compressed forms
plus `C.LWSP`, `C.SWSP` and `.rodata` `C.LW`), base 32-bit ALU/shifts/branches/jumps,
RV32M `MUL`/`MULHU`, and byte/word loads and stores (`check_rv32_sail_words.sh --full-fetch` PASS against
full `LeanRV32D.Fetch`). Upstream constructive degree-2 GF(2) ANF symbolic
execution (`RV32Anf`, `RV32SymEval`, `RV32MappedPermissions`) and downstream
signer proofs now cover all 17 Keccak absorption lanes, the full 24-round
`l_LeanKey_Fast_permute` (`494,488` steps), 18-byte randomizer squeeze (`902`
steps), and continuous `randomizerKeccakE2ERun_sail` (`0x10010 -> 0x15ef0`,
`steps + 495,390` steps on `chain.elf` `d9c679a7...`). In parallel, the
isolated offline fast-SCE resident-state candidate (`plugins/bao1x/hal/sce_fast*`
and `verification/FastSceEquiv.lean`) proves 50-word `MSG` retention and 32-byte
`counterSearch` equivalence, enforces fail-closed fault zeroization (`0` heap,
`432 B <= 512 B` static stack, exact `software.sig` `94123052...` parity), and
reduced emulated `signF` RV32 instructions by `64.83x` (`1,256,594,661 ->
19,382,023`) and combined SCE MMIO payload traffic by `6.19x` (`32.87 MB ->
5.31 MB`). An authorized physical KAX62A `sce-fast-probe` benchmark measured
**5.838771 s** (`1.97x` faster than `11.528571 s` naive SCE and `73.24x` faster
than `427.608172 s` software RV32, byte-identical to `software.sig`), and staging
`live_fast.sh` (`b5ff8d1c...`) measured **25.31 ms** for read-only `V` ReRAM key
restore + Keccak-256 verification. Dual-family read-only review
(Gemini 4 Carbon + MiniMax-M4, [quorum receipt](../receipts/quorum/wave-sail-keccak-sce-quorum.md))
verified the exact proof heads.

## Human Spec Card

- **Sources:** pin the exact upstream scheme, transaction verifier, optimized
  signer, compiler, Sail model, hardware interface and build inputs.
- **Kernel-checked:** selected application and compiler results exist. At
  `lean-native` `252914a`, nine linked functions cover 59 instruction words
  through return with composed fetch and clocked execution. Signer `24130ed`
  connects three standalone word kernels to both halves of Keccak chi,
  column parity and theta. Two families replayed the default compiler gate at
  `be35201` and the earlier two-kernel signer at `49b7d36`, not the full signer.
- **RTL-checked:** existing configuration and transfer checks do not prove
  the accelerator, storage, physical input or boot implementation correct.
- **Silicon-checked:** signed merge `b7dd5d2d8db4fff9f80414437c9335ba01b33751`
  records SW2 confirmation, retrieval and boot recovery (`live-sw2.sig`), and
  the 2026-12-15 `live_fast.sh` single-process SW2 run (`live-sw2-fast.sig`)
  adds continuous single-process `ttyACM0 -> ttyACM1` retrieval (`0.104 s`
  reconnect-to-verified) plus immediate post-sign `V` counter/journal agreement
  (`25.92 ms`). Both 5,646-byte signatures verify for `a0..c3` and fail for 36
  zero bytes. The separate public-vector `signF` benchmark measured 427.608172 s
  in software, 11.528571 s with naive per-call SCE, and **5.838771 s** with
  resident-state `sce_fast` (`25.31 ms` pre-sign / `25.92 ms` post-sign ReRAM
  restore + Keccak check on `live_fast.sh`).
- **Trust boundary:** the public message is not a transaction integration
  test. Read-only `V` confirms counter/journal equality rather than printing the
  raw numerical counter value, and physical runs do not establish 340,000-cycle
  endurance or power-cut safety.

## First actions

1. Reconcile local changes, open PRs, worker handoffs, pending builds and
   reviews against both repository heads. Preserve the existing demo and
   the original dirty checkout. Replay the merged receipt offline only.
2. Start the execution proof, transaction specification and offline profiler
   in parallel. Give each worker an isolated write scope. The integration
   owner composes the proofs and rechecks the combined result in pinned Lean.
3. Keep hardware work separate. No new signing ticket, reprovisioning,
   flashing, irreversible change or live transaction without specific prior
   authorization. Public test keys only. Never automatically retry a signing
   attempt. Continue offline work while awaiting any physical interaction.

## Milestones and acceptance criteria

### 1. Define exactly what the user authorizes

See the [draft interoperability candidate](TRANSACTION_TARGET.md). The
15 verifier fixtures check claims. Five frame vectors now reproduce both
hashes independently, not transaction acceptance. Keep the
transaction path disabled pending account, chain and approval decisions.

- [ ] Pin one Ethereum integration target and its independent verifier.
  Identify the transaction type, chain, account or contract, replay rules,
  encoding, domain separation and mapping to the scheme's 36-byte input.
  If several incompatible targets remain, ask for that choice before
  committing to a protocol. Do not invent a mapping or assume network support.
- [ ] Prove that the bytes authorized are the bytes signed and verified.
  Specify which fields the device can present and which host inputs remain
  trusted. A button press alone does not establish informed confirmation.
- [ ] Reproduce an accepted transaction offline and reject changes to the
  recipient, value, chain, nonce, payload and signature as applicable.
  Record whether replay rejection is enforced by the device or verifier.

### 2. Connect generated fetch to execution

`lean-native` `795347b` checks the combined software image's 42-byte
entry wrapper. Correct buffer roles reach the internal function with all
six scalar arguments shifted; other pointers stop without a data write.
`a6f3fdb` extends this path through the first 28 callee bytes. The local
RV32 proof now reaches the journal check with 13 registers saved and
all memory outside the 128-byte frame unchanged. `a639455` connects both
compiled journal exits to `Journal.coherent` for all input pairs. Passing
this check is not authorization. `ad0bc7a` also checks the recovered maximum,
length, press argument and strict exhaustion bound. These are input words,
not evidence of an SW2 edge or durable storage. `bd82662` connects the
36-byte message loop to the pre-call request and `prepareDemo`, including
the proposed ticket range. `f0cd9da` connects the supplied readback pair
to `enters` and proves accepted journal maxima advance by exactly one.
`67f945a` validates the combined two-range gather. On acceptance the
loaded run reaches `0x157d8` with the exact 72-byte `capturePublic`
result and the pre-call arena intact. Snapshot protection after this
point is open. With `cd5c012`, denied admission under the pointer,
stack, message and access conditions returns to the masked caller address
with the exact refusal arena, restored stack pointer and saved registers.
`18a97a8` validates the successful path's constant stores through `0x158d4`.
The model switches to a write policy excluding the snapshot, not a proven
firmware permission change. With `461cf8b`, execution reaches `0x15a80`
with all 42 scheme frame bytes and the first 50 of 128 randomizer input
bytes established. With `b0f840f`, `payloadRun` completes all 128 bytes at
`0x15c48` and `clearRun` follows the guarded 200-byte zero fill to `0x15c54`.
With `2f279e0` the continuous run reaches the first lane body at `0x15c68`.
All 17 lane input paths are checked from their loop-header invariants.
Next validate byte packing, padding XOR and stores, then close the loop
and connect the linked permutation. This is not Sail execution or proof
that the readback arguments came from nonvolatile storage.

Signer `24a37bc` with `lean-native` `d9da22f` validates the linked
576-byte gather inside `capturePublic` against the actual Lean result.
This uses local permission-checked RV32 execution, not Sail. Next connect
the entry guards, return and comparison branches, then discharge their
machine-profile obligations. The two-buffer harness is not deployed firmware.

- [x] Reconcile the C-enabled fetch fixture with the RV32IM execution
  profile. Derive subsequent fetch addresses from the evolving machine
  state, not a supplied list of expected PCs. Keep the split-path example.
- [ ] Use one configuration for fetch, decode, execute, PC update and
  return. Connect each of the nine existing definitions to its exact
  linked bytes and result. Recheck the full imported Sail reference and
  reject altered bytes, wrong mappings and invalid permissions.

### 3. Let real signer functions drive compiler work

- [ ] Compile actual Keccak-f[1600], Keccak-256 and SHAKE256 functions.
  Prove the lane representation, permutation, padding, absorption and
  squeezing against the reference, including rate boundaries.
- [ ] For each unsupported shape, retain the smallest real failing example,
  extend the reusable validator upstream in `lean-native`, then rerun the
  original function and a negative control. Never accept an unsupported case.
  Cover dynamic arrays, memory separation, loops, joins, register allocation,
  spills, calls, ABI preservation, stack bounds, relocation and loading as needed.
- [ ] Repeat for WOTS+, FORS, Merkle authentication, counter selection,
  serialization, verification, authorization and storage. A supported shape
  must not require a handwritten proof per signer instruction. No `lean-silicon`.

### 4. Protect release and persistent state

`dbafb88` proves that successful provisioned signing preserves the original
public inputs through all signing layers. The source-level fixed release
gate verifies before sealing and returns exactly the admitted reference
signature under a valid key layout. `releasePrepared` now uses the bounded
digest from the serialized randomizer and reconstructs all 16 FORS roots
in the arena. `verifyFors_exact` covers arbitrary openings, not just valid
signatures. `verifyFull_exact` now covers the entire bounded cryptographic
verifier, including the three WOTS+C checks, 5/5/18 Merkle paths and final
root comparison. `completeCheckedF` now captures the request, signs and
seals the post-verification arena. Lean proves exact returned bytes and
cleanup. The combined software RV32 replay now checks that the snapshot
is complete before the first arena write and then protects it in the
emulator. Next enforce that transition in firmware. The demo has not
changed. See the [verification ledger](VERIFICATION_ROADMAP.md) for the
distinction between the pinned verifier and the constructive upstream PR.

`8f16d94` extends the demo gate to the provisioned path at source level.
Arbitrary candidate bytes must verify against the pre-call public key and
request. Even successful release clears non-reply data in the returned
arena. The separate pre-call snapshot must still be realized safely in
zero-heap firmware. No physical or device enforcement claim follows.

`847bd68` adds bounded pre-verification cleanup and a standalone RV32IMAC
replay. It preserves the candidate's public fields, not their authenticity.
`e152e26` proves that comparing a separate 72-byte public snapshot before
preparation binds the local verifier to the original key and message.
`39fd408` proves fixed-buffer capture and preparation and replays both on
RV32IMAC. The emulator protects the snapshot; deployed memory isolation,
mandatory verification in the device path and immutable handoff remain open.
The shared byte-access shim does not enforce distinct pointer roles. Prove
the call site supplies separate buffers before extending the body claim.

- [ ] Bind one request to its confirmed message, retained public key,
  durable reservation and exact serialized reply. Implement a zero-heap
  on-device verifier and prove that only verified, unchanged bytes can leave.
  Reject stale, partial or invalid results and prove cleanup on failure.
- [ ] Prove the 340,000-attempt limit through cancellation, reset, interrupted
  writes and a counter increment followed by failed journal commit. Do not
  refund a consumed reservation. Separate safety from recovery availability.
  Use simulation for destructive cases. State physical endurance assumptions.

### 5. Optimize in parallel, one measured change at a time

The pinned public signing trace models 32,865,600 bytes of SCE state
traffic, excluding cleanup. This is not a timing attribution. Compare
against silicon phase counters before adopting a transfer optimization.

The host-only resident WOTS chain now checks 136 intervals. A 15-step
chain transfers 836 rather than 6,000 payload bytes in the callback model.
Before a benchmark, establish MSG retention and exclusive access, preserve
refusal and cleanup, and connect the candidate to the real chain call.
No firmware selection or physical run is authorized by this milestone.

- [ ] Measure input preparation, SCE setup, transfer and service, counter
  search, WOTS, FORS, storage, verification and transport separately.
  Report signing-only and end-to-end time separately, with clock calibration,
  sample counts, distributions, stack and memory use, and artifact hashes.
- [ ] Prioritize measured costs. Evaluate resident SCE templates and reduced
  transfers, WOTS fusion, streaming FORS and word-oriented Keccak. Keep the
  software oracle separate. Require equivalence and a measured benefit before
  adopting a change. Do not change signature format or scheme parameters.
- [ ] Gate deterministic caching on integrity, key/profile binding, restore,
  corruption refusal and least-counter correctness. Gate BIO parallelism on
  one worker fitting and winning after transfers, with deterministic results
  and explicit semantics. Reject unhelpful optimizations and record why.
- [ ] Pursue under one second for signing. Report the measured result even
  if slower. A speed target cannot justify skipping verification or controls.

### 6. Prove and reproduce one release candidate

- [ ] Compose source correctness, optimized equivalence, automatic translation
  validation, exact linked segments, loading, startup and hardware contracts
  for one identified ELF and payload. Tie the installed identity to the same
  build. Do not transfer proofs from the software fixture to the SCE image.
- [ ] Publish clean-build commands, dependency pins, hashes, proof and axiom
  audits, rejected mutations, performance results, architecture and remaining
  assumptions. Independently rebuild and obtain authorized physical evidence
  for that candidate without overwriting the preserved demo.
- [ ] Obtain independent read-only review by two model families at each major
  gate. Use the live catalog, request Gemini Carbon when available, record gaps
  and substitutions, resolve material findings and recheck the exact head.
  An unavailable quorum is not approval. Use scoped signed contributions.

## What is not part of the claim

Tests are not proofs. No `sorry`, `admit`, unsound axioms, circular premises,
vacuous specifications or hidden semantic assumptions. Separate Lean proofs,
replays, RTL checks, silicon measurements and external contracts. No claim of
universal Ethereum acceptance, production key safety or general compiler
correctness outside the supported subset. Report progress by removed trust,
real functions covered and measured latency, not theorem count.

## Checks

From a signer checkout containing PR #5, replay the pinned offline verifier
in the silicon receipt. Check the captured bytes before running it:

```sh
git merge-base --is-ancestor b7dd5d2d8db4fff9f80414437c9335ba01b33751 HEAD
(cd refs/lean-sphincs && sha256sum --check SHA256SUMS)
printf '%s  %s\n' c4695ca32e892dea01f77d1535bed0482204c3f65590545935a49e7d98fbca85 receipts/silicon/live-sw2.sig | sha256sum --check
```

From the signer root, exercise the modeled release gate on the pinned public
fixture and check the independent verification and cleanup obligations:

```sh
lake build reply-kat && .lake/build/bin/reply-kat
python3 -B scripts/axiom_audit.py --check
bash plugins/bao1x/offline/checked_provision.sh --proof
python3 -B scripts/test_frame_policy.py
```

From `lean-native` with the pinned toolchain and generated model, run:

```sh
lake build LeanNative.Proofs.AxiomAudit LeanNative.Tests.AxiomConeTests lean-native
.lake/build/bin/lean-native lint
python3 -B scripts/check_rv32_crypto_words.py
bash scripts/check_rv32_sail_words.sh "${RV32D_MODEL:?set the pinned Lean_RV32D directory}" --full-fetch
```

These are baseline checks, not final acceptance. Add exact commands and
results for each newly covered workload to the verification ledger.
