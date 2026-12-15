# Verification roadmap

Current priorities: [signer-first roadmap](SIGNER_FIRST_ROADMAP.md).
PR #5 (`b7dd5d2`) records the successful physical SW2 capture and recovery.
Offline replay of the merged 5,646-byte signature accepted `a0..c3` and
rejected 36 zero bytes. Both Astra and substitute Antigravity Carbon passed
the default `475ccac` fetch replay. Subsequent isolated default replays
(`03556b2c` event 436 and `581882fc` event 4619) covered `be35201` and
`49b7d36` chi and parity, not theta, full `RvfiDii` or installed firmware.

### 2026-12-15: unified C-enabled Sail RV32IMAC refinement, continuous 24-round randomizer Keccak-256, and fast-SCE equivalence

- Compiler `276c54c` (PR #264 `276c54c1e0768f3ad75548c9d7e18c5feb4dd4ff` on `main` `32bb904` following PR #258 / #261; mirrored at `2c54daf` on `proof/rv32-buffer-protection`) and signer `55411f6` (PR #4 `55411f678828cf130237302612e5cee7056c45d3`)
  establish unified single-machine C-enabled Sail RV32IMAC refinement (`SignerConfig`,
  `SignerUnified`, `SignerStep`, `SignerMapped`, `SignerDecode`, `SignerFetch`,
  `SignerWindow`, [Spec Card](../../lean-native/SPEC_CARDS/RV32_SAIL_UNIFIED.md)).
  `Bare.toSysConfig` derives `DataMem.SysConfig` directly from fetch `Bare.RegionConfig`
  (`toSysConfig_coherent`), eliminating separate fetch/data CSR snapshots across
  `signerCaptureConfig` and `signerSealedConfig`. `check_rv32_sail_words.sh --full-fetch`
  verified `Kernel.isDefEq` against full generated `LeanRV32D.Fetch` on word ELF
  `bd4ee2c59c155af5a905c07d8b6bf4a34bdbcbd4c3fb6f0dd26bd72536c9cc1a`. Negative controls
  refute mutated instruction slices (`rejectMutatedSailCode`), out-of-range PCs
  (`rejectOutOfRangeSignerPC`), and unauthorized stores to the post-capture read-only
  snapshot `[0x60000, 0x61000)` (`rejectReadOnlySnapshotStore`) and RX code window
  `[0x10000, 0x20000)` (`rejectRxCodeStore`) on `Bare.toSysConfig`.
- Compiler `e9267e6`, `5b8ec50`, `d1c9ed9` (merged to `main` via #261 `32bb904`) add symbolic byte-packing (`RV32BytePath`,
  `RV32ByteValue`), `.rodata` mapped permissions (`RV32MappedPermissions`), and
  constructive degree-2 GF(2) ANF symbolic RV32IMAC evaluation (`RV32Anf` through
  `RV32SymEval`; `1,604` pure-kernel + `16` LRAT theorems in `AxiomAudit.lean`,
  `{propext, Quot.sound}` only, `lean-native lint` PASS). Signer `6a44e52`, `fc9b298`,
  `abf267b`, `670f1ab`, `9bbcf9a`, `55411f6` prove all 17 Keccak absorption lanes
  (`permuteCallRun`, 74 ELF mutants rejected), the 24-round `l_LeanKey_Fast_permute`
  (`0x1003a..0x10ec2` + `.rodata` `0x1a59c..0x1a650`, `1,244` instruction boundaries, `494,488` steps against
  `Keccak.keccakF1600`, `.text` and `.rodata` mutants rejected), 18-byte post-permute
  squeeze (`squeezeRandomizerRun`, `902` steps, 13 ELF mutants rejected, 5-reservation
  Unicorn E2E replay PASS), and unconditional continuous `randomizerKeccakE2ERun` plus
  its unified Sail lift `randomizerKeccakE2ERun_sail` (`0x10010 -> 0x15ef0`,
  `steps + 495,390` steps on combined ELF `d9c679a7834ed470f403f1a3d94a9a56f99af5a6af3b9f4328d28ded7b8b21ad`,
  with `CodeBacked` preservation and `e2eCodeSlicesWitness`). Initial `RomBacked`
  backing of `.rodata`, platform PMP/PMA boot programming, and remaining `signF`
  WOTS+/FORS/Merkle/verifyFullF/sealReply compiled slices in the combined ELF remain open.
- Signer `a627a31`, `3d2958d`, `9bbcf9a` add the isolated offline fast-SCE candidate
  (`plugins/bao1x/hal/sce_fast.c`, `sce_fast_resident.c`, `sce_fast_internal.h`) and
  constructive equivalence proof (`verification/FastSceEquiv.lean`, registered in
  `scripts/axiom_audit.py` across `670` declarations within `{propext, Quot.sound}`).
  Boot KAT patches `[9, 15)` and `[15, 16)` discharge retention across all 50 `MSG`
  words (`bootCheck_sound`, `bootCheck_sound_nonvacuous`); `counterSearch_all_steps`
  covers all 32 `HOUT[0..7]` bytes; stack-buffered `HOUT` reads check `sce_idle()`
  before writing `arena`, wipe destination slices on any fault, and latch `sce_fail()`
  on invalid arguments (`test_sce_fast.py` `5/5` PASS, `0` heap, `.su = 432 <= 512` B,
  `sign.elf` `4b0913e08579e5c6fe957a3bbc22b67fa30f010ec5dcf12851d4f48d3f773e38`). On
  the full 82,164-permutation `signF` vector (`00..1f`, `a0..c3`), `bench_sce_fast.py`
  verifies exact `software.sig` (`94123052...`) parity + 64 KB wipe while cutting
  emulated RV32 instructions from `1,256,594,661` to `19,382,023` (`64.83x`) and
  combined `MSG`+`HOUT` MMIO payload from `32,865,600` B to `5,313,184` B (`6.19x`).
  Authorized physical KAX62A benchmarking (`run_sign_probe.py --sce-fast`, `sign.bin`
  `4dfdf927a028e4a4a5f4d21ebea44bdb70dfecf5c817249bc415fd46ee7bf2fd`, UF2 `990ef30e...`)
  measured **5.838771 s** (`1.97x` faster than `11.528571 s` naive SCE, `73.24x` faster
  than `427.608172 s` software RV32) with byte-for-byte equality against `software.sig`,
  and `live_fast.sh` (`live.bin` `b5ff8d1c82625f80a9f274ebe18537b4ba8202d75dac9e3082651f0030f48cb6`)
  measured **0.025309 s** on pre-sign read-only `V`, captured a single-process physical
  `SW2`-authorized signature (`receipts/silicon/live-sw2-fast.sig`, `c4695ca3...`,
  `ttyACM0` USB `24` -> `ttyACM1` USB `25`, `0.104 s` reconnect-to-verified), and
  passed post-sign `V` counter/journal agreement in **0.025919 s** before `boot1` recovery.
- Independent read-only dual-family review ([quorum receipt](../receipts/quorum/wave-sail-keccak-sce-quorum.md)):
  Gemini 4 Carbon (`eaeb8e64-61d0-429f-aa89-b76cf3eb6a72`) and MiniMax-M4 (`1a6344fe-9208-4135-b04d-9d42519973f2`) audited `276c54c1e0768f3ad75548c9d7e18c5feb4dd4ff`
  and `55411f678828cf130237302612e5cee7056c45d3`, confirming all six Round 1 findings (`[F1]` through `[F6]`) closed.

### 2026-12-14: register kernels and signer evidence

- Compiler `068ab62` (`Bare.refineRun`) connects covered local permission-checked runs to
  generated fetch, decoder-prefix, execution and PC effects with C enabled.
  `refineListed` discharges dynamic coverage from a static listing. The
  `chiResult`, `parityResult` and `thetaResult` proofs for word ELF
  `bd4ee2c59c155af5a905c07d8b6bf4a34bdbcbd4c3fb6f0dd26bd72536c9cc1a`
  now require identical outputs under C off and C on. This covers full-size
  register instructions and return on a fixture page, not compressed
  instructions, the generated whole step or the combined signer ELF.
  The clean default replay checked all nine compiler fixtures and three
  signer kernels; this run did not use `--full-fetch`.
- Compiler `eef79ce` propagates symbolic byte loads through shifts and
  logical operations, including compact encodings. This extends local
  validation only. Carbon event 7046 and Astra event 536 passed the earlier
  `bd9b997` / `b0f840f` input and clearing review, not these new changes.
- `16ab8d7`: `plugins/bao1x/offline/test_sce_chain.py` checks all 136 intervals against
  pinned Python, including ordered transfers and padding. Failure controls
  check nonpublication. The 15-step model counts 134 MSG writes and 75
  HOUT reads, 836 bytes excluding polling, setup and cleanup. The Lean
  `ResidentTemplate.all_steps` proof is conditional on unchanged words
  outside 9 through 14. It is not C refinement or hardware evidence.
  The measured SCE signing baseline remains 11.528571 seconds.

- `2f279e0` adds `RV32BytePath` for resolved arithmetic, unsigned branches,
  compressed literals and jumps over symbolic byte loads. `absorbRun`
  reaches `0x15d1a` from entry via six setup instructions, then `0x15c68`
  with eight input bytes in registers. `selectLane` checks the same header
  for each index below 17 given its live values, with 24 steps for data
  and 26 for the zero-input padding lane. These paths preserve memory.
  `randomizerKeccak` connects the source digest to the single padded block.
  Five Unicorn runs reached `0x1003a` with 264 ordered byte reads, 136
  stores and the expected 200 state bytes. This is not a linked proof of
  the packing, XOR, stores, loop induction or permutation call. The checker
  extracts 22 slices (1,940 bytes, including instructions not yet proved),
  rejects 68 ELF mutants and checks ten placement controls. Astra event
  502 and Carbon event 6810 passed earlier staging at `3ad6eb7` / `461cf8b`.
- `b0f840f` adds `RV32PartialFill.checked_fill` for a register-based call
  with positive length bounded by a separate capacity. `payloadRun` checks
  114 instructions to `0x15c48` using the previous block's live values.
  `clearRun` follows 814 more steps through the call, guard, 200 iterations
  and return to `0x15c54`. The state is zero, the flag is clear, and bytes
  `[700,828)` equal the original key, seed, scheme frame and message in
  order. The source `hashAt` result equals the first 18 Keccak-256 bytes
  of that memory block. No compiled permutation or digest output is claimed.
  Unchanged exterior is relative to post-spill memory, not stack erasure.
  Five Unicorn traces check all 200 stores, registers, arena and snapshot.
  Extraction checks 21 slices (1,560 bytes across both paths), 66 ELF
  mutants and eight placement controls. Carbon event 6810 passed `3ad6eb7`
  / `461cf8b`; the new live-register and exterior claims address its staging
  boundary warning. Astra event 472 passed `60a7609` / `18a97a8`. Neither
  verdict covers this extension. Physical write enforcement remains open.
- `461cf8b` validates interleaved full-width immediate, byte load and byte
  store instructions. `RV32ByteStream` tracks literals and initial-memory
  bytes, rejecting unresolved addresses and reads of previously written
  locations. `verification/CheckedStaging.lean.in` composes 107 more
  instructions with `contextRun` on one fetch map. At `0x15a80` the status
  remains clear, the complete frame is at 536, and the 50 bytes at 700
  equal `randomizerInput` from the original request. The snapshot, stack
  pointer, arena base and conditional code backing are preserved. The
  continuous run uses the union policy, not hardware permission enforcement.
  Extraction checks 19 slices (1,092 bytes across both paths), 62 ELF
  mutants and four placement controls. No hash execution is claimed.
  Carbon event 6432 passed `e2098d4` / `18a97a8`, not staging. Astra event
  442 passed `b0aad21` / `cd5c012`, including eight extra refusal traces.
- After `e2098d4`, `contextRun` exports the pre-store arena representation,
  post-spill exterior and preservation outside the 38 permitted bytes.
  `verification/RandomizerSource.lean.in` connects `randomizerF` to the
  128-byte pre-hash input and projects all four fields from `randomizer_input`
  after status clearing. Five Unicorn traces check 50 reads and 55 stores
  to `0x15a80`, then the first frame byte at offset 750 to `0x15a84`.
  These traces do not extend the linked execution theorem past `0x158d4`.
- `18a97a8` adds automatic literal propagation for full-width immediate
  assignments and byte stores, rejecting unknown operands and checking
  ordered effects and live outputs. `verification/CheckedContext.lean.in`
  composes capture and 63 more instructions on one loaded fetch map, with
  SP initially `0x30000`. At `0x158d4` the status byte is clear and offsets
  536 through 572 match the first 37 of 42 `FRAME` bytes from `contextF`.
  The remaining five stores are interleaved with randomizer input staging.
  This scheme context is not Ethereum transaction domain separation.
  `sealedSnapshot` preserves the represented snapshot for any successful
  continuation with writes restricted to the frame and arena. `contextRun`
  also gives continuous execution under the union of both write policies;
  this wider policy does not itself protect the snapshot. No MPU operation
  is claimed. Unicorn externally sets the page read-only and checks exact
  stores, arena, snapshot, SP and PC for five reservations. Extraction checks
  18 slices (664 bytes across both paths), 60 mutants and two placement cases.
- Carbon event 6049 passed refusal at `b0aad21` / `cd5c012`. Stack residue,
  physical permission enforcement and readable-input premises remain open.
- Astra event 408 and Carbon event 5636 passed the earlier combined gather
  at `5cf8ec6` / `67f945a`. Neither review covers the later context block.
- `cd5c012` adds fixed-pointer call/return, full-region fill setup, counted
  byte fill, marker store and compressed restore validators. The combined
  ELF checker now extracts 17 slices (412 bytes across both paths).
  `verification/CheckedRefusal.lean.in` composes `readbackRun` under
  `enters = false` with the actual decrement guard at `0x10000`, fill at
  `0x19530`, marker store and epilogue. `refusalRun` establishes the masked
  return PC, arena pointer in `a0`, original SP, `ra` and `s0..s11`, and
  `Represents` for `completeCheckedF`: no signed bytes, reply length zero,
  all 65536 bytes zero except byte 646 set to one. Outside the arena the
  result equals post-spill memory, not an erased stack. This needs correct
  pointer roles, an aligned stack with room below the arena, readable
  matching message mapping, permitted spills/reloads and writable arena.
  It does not cover bad-pointer traps, faults, interrupts or a later refusal
  after signing. The checker rejects 58 ELF mutants. Unicorn independently
  exercises four entry-to-return refusals with stack and buffer guards.
- Astra event 371 passed `e2d4c13` / `f0cd9da`. Carbon event 5636 passed
  `5cf8ec6` / `67f945a` and noted missing concrete code backing and exit
  registers. `backedWitness` overlays the loaded slices on arbitrary data
  under each restricted write policy, preserving data above the slices.
  `captureRun` now exports SP, `s0`, `a0`, `a4` and the recovered `a6`.
  These model witnesses do not establish loader or physical protection.
- `67f945a` adds a loaded two-range gather validator with a terminating
  loop proof, relocated controls and 20 rejections. `captureRun` in
  `verification/CheckedCapture.lean.in` composes ten slices (280 bytes) on
  one fetch map starting at `0x10010`. Under `enters`, a represented arena,
  the prior stack conditions, readable public ranges and writable snapshot,
  the run reaches `0x157d8`. For all 72 indices the selected offset is
  below 65536, so the 16-byte zero-fill fallback is unreachable. The result
  represents `capturePublic` for any initial scratch, retains the pre-call
  arena and leaves all bytes outside the snapshot as they were after spills.
  `capturePermissions` gives a restricted stack/snapshot write policy and
  public-only read policy. Initially read-only, data-backed fetch bytes
  remain backed. This conditional result does not establish a physical MPU,
  immutable snapshot lifetime, stack clearing or Sail execution.
  Unicorn separately checks the exact 108 reads and 72 writes for five
  reservations. The extraction suite checks ten slices and rejects 38 mutants.
- Astra event 334 passed `94c3b0f` / `ad0bc7a`. Carbon event 5219 passed
  `e2d4c13` / `f0cd9da`, noting separate fetch/data and upfront readability.
  The new conditional code preservation result does not discharge initial
  placement. Neither review covered the combined gather.
- `f0cd9da` validates the paired update at `0x15768`. `readbackRun` in
  `verification/CheckedReadback.lean.in` composes seven loaded slices
  (212 bytes) from `0x10010` under the message and stack conditions below.
  The local RV32 execution reaches `0x15784` exactly when `enters` is true,
  otherwise `0x156d0`. `enteredBudget` proves both pairs valid, exact
  replacement of the selected slot with its peer unchanged, and an increase
  of one in the maximum, capped at 340000. No premise of an atomic write
  is needed for this comparison of supplied arguments. They are not yet
  tied to physical reads, freshness, power-loss behavior or rollback safety.
  Memory at either exit is still the post-spill memory, not a wiped arena.
  The compiler also checks a relocated fixture and 11 rejections. Unicorn
  separately exercises both directions, zero, last reservations, stale,
  swapped and independently corrupted words, and direct wrap rejection.
- Carbon event 4844 found no blocking defect in `94c3b0f` / `ad0bc7a`
  and flagged cached source modules and missing extraction controls.
  `scripts/check_checked_entry.py` now rebuilds the signer dependencies of
  `Spec.Fast.CheckedCleanup` in an empty temporary project, checks defining
  modules and compares source contents after replay. All 26 strict roots
  passed. The extractor checks all seven slice boundaries and rejects 35
  mutants. Compiler modules still use the normal Lake build. Extraction,
  toolchain identity, firmware installation and hardware remain separate.
- `bd82662` validates initialization and an early-exit affine byte loop.
  `verification/CheckedMessage.lean.in` composes the six loaded slices of
  the same software ELF, from entry to rejection (`0x156d0`) or reservation
  check (`0x15768`). `messageRun` relates the exit and recovered register
  to `prepareDemo` on the original request. A mismatch or failed scalar
  guard gives zero; reaching readback proposes `recover + 1` in 1..340000.
  Inputs require readable bytes at `0x401f4..0x40217` equal to request
  offsets 500..535 and initial SP at most `0x40000`, in addition to the
  frame conditions. The spill proof preserves those bytes. The local model
  separates fetch and data; this is not physical code protection or a
  durable reservation. The loop preserves memory and registers `a2..a6`.
  `checked_provision.sh --proof` checks 21 strict roots, 11 new mutations
  and a separate Unicorn read trace for success and each first mismatch
  (no writes during comparison). The trace is not a formal timing claim.
  The compiler fixture changes displacement, bias and addresses.
- Carbon event 4543 and Astra event 301 independently passed entry and
  frame scope `1e356c4` / `a6f3fdb`. Their stack-placement warning motivates
  the explicit bound above. Neither review covered the later branches.
- `lean-native` `ad0bc7a` validates the additional 32 bytes at `0x1571c`
  in the pinned combined software ELF. `guardRun` composes all four loaded
  ranges under the same fetch, pointer and stack conditions. `admissionResult`
  proves the message-check path at `0x1573c` has `a6 = Journal.recover`,
  coherent inputs, length 36, press word exactly 1 and maximum strictly below
  340000. Otherwise the PC is `0x156d0` and the Lean application refuses
  and clears the arena except marker 646. `guardTicket` relates this split
  to `prepareDemo` with the original `matchesDemo` test still outstanding.
  No proof of the compiled wipe, message reads, physical SW2 or durable
  reservation follows. The `--proof` replay checks 17 strict roots, ten
  guard mutations and 4320 additional Unicorn combinations. A relocated
  fixture changes all three constants and checks 11 rejection cases.
- Compiler `a639455` validates the 38-byte bounded-pair branch of the same
  software ELF. `journalRun` uses the real `Journal.coherent` and one loaded
  fetch map from `0x10010`, with pointer, SP and store conditions as below.
  In 30, 31, 33, 35 or 37 local steps, original `a4,a5` reach `0x1571c`
  iff both are at most 340000 and either both zero or adjacent; otherwise
  execution reaches `0x156d0`. The branch leaves saved memory unchanged.
  `journalRefusal` connects this rejection to source-level silence, size
  zero and a cleared arena except marker 646 for any request and scratch.
  It does not execute the compiled wipe. Even a coherent exhausted pair
  still needs a separate exhaustion test. No persistence or Sail claim.
  `checked_provision.sh --proof` now checks 12 strict roots including eight
  journal mutations, plus a separate 144-pair Unicorn comparison. A second
  compiler fixture changes the PC and limit and rejects 11 variants.
- `checked_provision.sh --proof` with compiler `a6f3fdb` also extracts the
  first 28 bytes at `0x1568e`. `frameRun` composes the accepted entry and
  compressed saves on one fetch map, ending at `0x156aa` after 27 steps.
  Given aligned SP with room and permitted stores, SP drops by 128,
  `ra` and `s0..s11` read back exactly, and all bytes outside the frame
  agree with initial memory. `frameWitness` realizes both mappings and
  write access with SP `0x30000` and only `[0x2ff80,0x30000)` writable.
  Without stack placement constraints this does not imply non-aliasing.
  Eight strict roots include rejection of changed allocation, register,
  slot and truncated bytes. The offline extractor rejects 30 mutants.
  Compiler audit and lint passed, including a separate 16-byte frame.
  The remaining 16,006 callee bytes, physical permissions, restoration,
  stack erasure and Sail execution are not established.
- Carbon event 4192 and Astra event 266 independently replayed `359fa40`
  with `5e870e3`, with no blocking findings in that scope. They do not
  cover the later entry and frame proofs. Snapshot protection remains
  external, and the standalone gather proof does not cover this ELF.
- `bash plugins/bao1x/offline/checked_provision.sh --proof` validates
  the 42 bytes of `checked_entry` in the same `d9c679a7` ELF below.
  `lean-native` `795347b` checks two distinct pointer roles, six compressed
  argument moves and the tail jump. For any fetch containing the entry,
  registers and data, `checkedRun` in the local `RV32Permissions` model
  reaches `0x1568e` in 13 steps iff `a0 = 0x40000` and `a1 = 0x60000`
  at entry. The six remaining arguments become `a0..a5`; link, stack
  pointer and data are unchanged. Otherwise 3 or 6 steps reach `0x10038`
  with unchanged data, where the model has no next step. This does not
  model a hardware trap handler. Four strict roots include a loaded witness
  and rejection of eight mutants. A separate backward jump fixture tests
  other buffer addresses. Compiler build, cone audit and lint passed.
  ELF extraction is external; at this revision the callee's 16,034 bytes, memory mapping
  at runtime, Sail correspondence and physical snapshot lifetime remain open.
- `Spec/Fast/CheckedCleanup.lean` proves the complete entry's returned
  arena byte by byte for any layout: success retains only the 5,646-byte
  wire; refusal, including denied admission, returns size zero and only
  byte 646 set to one. Lean 4.36 build passed 206 jobs, strict audit 649
  declarations. Carbon event 3856 and Astra event 226 independently passed
  `ee24bfc`, not this new combined image or the external upstream builds.
- `bash plugins/bao1x/offline/checked_provision.sh` with `UNICORN_PYTHON`
  and compiler `5e870e3` regenerates the public `80..9f` host fixture and
  emulates the combined software `completeCheckedF` via `checked_entry`.
  ELF `d9c679a7834ed470f403f1a3d94a9a56f99af5a6af3b9f4328d28ded7b8b21ad`,
  flat `1b9d3e64b56a9921a035a3b8ac9831d11c1b1b355eaa728f2207cfeddc6f3869`.
  Text 38,478 bytes, static frame sum 1,184, observed stack span 672.
  Five pointer traps left both buffers unchanged. Eight admission controls
  and 36 message mutations refused. With simulated final reservation 340000,
  the clean run matched the SW2 KAT and Python. Changing byte 28645 at the
  first verifier layer after checking the whole candidate caused exact
  refusal. Both outcomes checked the full arena and snapshot page. Copy and
  fill helpers passed region and bounds controls. The decrement shim accepts
  only the static snapshot. No allocator symbols or relocations.
  Unicorn checked the snapshot before allowing the first arena write and
  made its page read-only at that point. This is external enforcement, not
  firmware protection. The uninstrumented success also matched. No claim
  about later faults, stack erasure, unverified retained-key integrity,
  real journal durability, ELF loading, SCE timing or transaction support.
- `lean-native` `5e870e3` proves failure iff a required gather access is
  denied. `first_denied` locates the last successful machine state, including
  a successful load before a denied store, exact copied prefix, unchanged
  source and frame. `prepare_fixed.sh --proof` passed seven audited roots
  including `captureDenied` and `deniedWitness` for the same 576-byte body.
  Every destination position can be uniquely denied with code protected.
  This is a local permission stop, not a Sail trap, rollback or recovery.
- `python3 -B scripts/measure_sce_transfers.py` derives 16,432,800 bytes
  in each direction for signing from the 82,164-permutation host trace,
  assuming one SCE call per permutation. Between markers, cleanup adds 200
  written bytes and no reads of HOUT. Six `scripts/test_sce_transfers.py`
  tests passed. These count source-level accesses, not bus traffic, poll
  latency or silicon speedup. The measured baseline remains 11.528571 s.
- Independent Carbon event 3537 and Astra event 204 passed `304153a`
  within the standalone scope. `ee24bfc` addresses the original-buffer
  release warning at source level. Combined runtime review remains open.
- `verifyArena_frame` preserves every byte from offset 23000 onward.
  `verifySeal_exact` proves whole-buffer equality after sealing the final
  verifier state, not a second copy of the input. Nonzero entry status
  refuses before hashing. The stale-reply mutant fails `FailureWipe`.
  `completeChecked_refines` relates the new, undeployed `completeCheckedF`
  entry to `finishFixed`. With valid key layout, `checked_sign_upstream`
  gives the exact optional signature on the pre-call message at `a6d1db6`.
  `checked_release_upstream` requires no key layout for successful release
  but uses the constructive verifier at `fea4f667`. Both use the forward
  permutation contract. Both upstream checks passed, as did Lean 4.36
  (204 jobs), the 645-declaration strict audit and `reply-kat`.
- `bash plugins/bao1x/offline/verify_seal.sh` checks the standalone seal
  stage. ELF `86c5a223b0c3823684e2e5fdff7a486fc7e092bad4e5d6b7f4421ea8d32fa678`,
  flat `bd337deb3a7cd113ba0e0501aa7af3bd8276fa4fbc057a48bbdfe4cfff286055`.
  Text 10,920 bytes, static frame sum 384, watermark 376. Two scratch
  variants of one valid vector, 15 one-bit changes and 255 prior failures
  matched Python, the returned pointer and all 65,536 bytes. No allocator
  or decrement symbol. This is flat-image emulation with copy/fill shims,
  not a memory proof, stack scrub, combined signing run or hardware timing.
- `verifyFull_exact` in `Spec/Fast/VerifyDigest.lean` equates the bounded
  verifier to `LeanKey.verify` on the arena key, message and 5,646 signature
  bytes when status is zero, and to false otherwise. `verifyWots_exact`
  covers arbitrary supplied counters and chain values, `verifyPath_exact`
  handles heights through 18, and `verifyLayers_exact` propagates failure
  through the three layers. The first-root-byte omission mutant is refuted.
  At `304153a`, `releasePrepared` called `verifyFullF`. Lean 4.36 default build passed
  198 jobs, strict audit 634 declarations, `reply-kat` passed including
  changed counters and paths. Both `bash scripts/check_upstream.sh` and
  its `--constructive-verifier` variant passed. Only the latter establishes
  `verifyFull_upstream` under the forward permutation contract, using
  `fea4f667` (open upstream PR 100), not the `a6d1db6` pin.
- `bash plugins/bao1x/offline/verify_full.sh` with `UNICORN_PYTHON` as for
  preparation: standalone RV32IMAC ELF SHA-256
  `65b1f6476cd3bfe165ee9343667036395719d250b9b9324c46b2c31f28ca6f1e`,
  flat `27dbb9bb8f6e016e3d23637ec193d54632fb666e2165759f807db62a9b885a37`.
  The linked verifier matched Python on the same valid vector with zero
  and dirty scratch, 15 one-bit changes and 255 nonzero statuses. Public
  fields and signature were unchanged on success. Text report 11,228 bytes,
  static frame sum 416 bytes, observed stack watermark 344 bytes. No allocator
  symbols. The offline shims assume a single static arena, with checked
  decrement, copy and fill. `verify_wots.sh` separately passed 123 cases
  (448-byte frame sum, ELF `272c443cd09a67876eb2a744a12cbaa86020e463c777fa8e0fcf93a253b3ee84`).
  These flat-image replays are not load, stack, compiler or deployment proofs.
- Astra `f8ad3fab` event 172 and Carbon `c4ab4efa` event 3141 independently
  passed `f9e2d47` FORS. Carbon flagged unmigrated legacy ELF layouts,
  including `snapshot_guard.sh`, as a boundary warning. Do not treat their
  flat replays as globally validated ELF loading. The full verifier uses
  separate header and text pages. New verifier review remains pending.
- `Spec/Fast/VerifyFors.lean` proves the ten sibling choices, addresses,
  all 16 roots and final compression agree with `LeanKey.forsPkFromSig`
  for arbitrary arenas and UInt32 tree and leaf values. `verifyFors_exact`
  preserves all offsets from 400 except `[610,628)`, `[700,1028)`,
  `[4096,4114)` and `[22528,22816)`. `verifyFromDigest_exact` composes
  this with the existing release model. The kernel rejects reusing the
  low direction bit at all heights. Native `reply-kat` rejected a changed
  final FORS node with matching wire bytes. Lean 4.36 default build passed
  182 jobs and strict audit 614 declarations. Astra `f8ad3fab` event 125
  independently passed the earlier release through `d2e2509`, not this work.
- `bash plugins/bao1x/offline/verify_fors.sh` with `UNICORN_PYTHON` as for
  preparation: RV32IMAC standalone column ELF SHA-256
  `c432fe912330f917c92390205e519b881b53dfb266c903668c855644fad2b928`
  passed 64 boundary/mixed inputs, 176 mutations and 256 status cases.
  Full FORS ELF `0847238b369ff199cf256e3a56eada2e12d617afab663c4f9e822abb68265f59`
  matched Python on five inputs, including every saved root and final key.
  Static stack sums were 432 and 368 bytes respectively, with different
  optimization flags and no allocator symbols. This is not a stack proof,
  whole-verifier ELF, silicon measurement or proof of compiled execution.
- Carbon `c4ab4efa` event 2400 independently replayed `b2167e8` / `d9da22f`,
  complementing Astra `03556b2c` event 470 for the gather body only.
  Confirmed mapping defect (executable-reproduced): the old capture ELF
  placed both header and text at `0x10000`. The verifier digest fixture
  used the same linker layout. Both now place headers at `0xf000`, check
  the global load table with page granularity and pin the unchanged flat
  binaries. New ELF SHA-256 values, superseding historical pins below:
  capture `6e3ea5a62cc279b0224661e0aaed6d9700c72dbfe9d0ec1474bd1dbda74bf4aa`,
  digest `a643d4e925ef295fa2c2c272dec522c49f09b9ad936fdc670fb577a8a9cc6b40`.
  Both emulator checks and the capture body proof passed again. Standalone
  capture replay now runs Lake dependency validation before re-elaboration,
  not a hermetic rebuild. Boundary warning: the common shim permits either
  base for small offsets. A caller must establish distinct buffers; neither
  a successful guard nor the body theorem proves that. Denied access and
  partial writes remain outside the successful execution proof.
- `ffc16bf` passed native `reply-kat` including a modified R with matching
  wire bytes. This is separate from the archived SW2 replay.
- `Spec/Fast/VerifyDigest.lean`: `verifyDigest_exact` proves the decoded
  index and 16 FORS indices match the reference digest for arbitrary arenas.
  The input is serialized R, public seed, root, frame and message. At offsets
  400 and above only `[536,610)` and `[700,832)` may change. The stale R
  mutant is kernel-refuted. `checkDigestFixed_iff` binds the hybrid check to
  the request and wire, and `releasePrepared_exact` preserves the previous
  release contract. Default Lean 4.36 build passed 176 jobs, strict audit 599.
  `bash plugins/bao1x/offline/verify_digest.sh` (same `UNICORN_PYTHON` as
  preparation) pinned standalone RV32IMAC ELF SHA-256
  `c88abcc263c44c6b3bcb1c77508dc889c7f63fd17d3406d6486962b466843700`.
  Static stack report 96 bytes, no allocator symbols. Python Keccak and
  frame comparisons passed 66 prepared inputs, 720 single-bit changes and
  256 dirty status values. This primitive preserves status, it does not
  authorize release. Emulation is not a compilation proof or silicon timing.
  FORS, WOTS and Merkle verification remain list-based. No firmware change.
- `dbafb88`: for arbitrary request arenas, successful `signProvisionedF`
  preserves every byte in `[400,536)`. This includes the public seed, root
  and message needed for `checkFixedProvisioned_iff`. It is not a claim of
  erasure. `releaseFixed` checks the prepared signature before sealing.
  `releaseFixed_iff`, `releaseFixed_cleanup` and `releaseFixed_refusal` cover
  arbitrary candidates. Denial wipes the returned candidate arena except
  the status marker. The missing-press mutant is kernel-refuted.
  `finishFixed_exact` connects admission and a valid restored standard key
  layout to the optional reference signature, without a public-field equality
  premise. This pure source model still uses lists and does not change the demo.
  Lean 4.36 default build passed 172 jobs, strict audit 589 declarations,
  native `reply-kat` passed, and the linked capture replay stayed green.
- `7e003bd`: `bash plugins/bao1x/offline/snapshot_guard.sh` with the same
  Unicorn environment checked eight legal reads/writes and twelve traps
  before data access on a standalone build of the two-buffer shim. This is
  not a guard proof. All twelve phase tests passed including equal-total
  relabels and count-preserving sponge changes against the ordered trace.
- Astra `f8ad3fab` event 93 confirmed the earlier phase-label fix through
  `a298894`. Astra `03556b2c` event 470 independently rebuilt the pinned
  capture image, replayed the five proof roots and decoded all 72 pairs
  at `b2167e8` / `d9da22f`. Neither review covers `dbafb88`.

- `24a37bc` and upstream `d9da22f`: from the sibling `lean-native` checkout
  build `lake build LeanNative.Semantics.RV32Gather LeanNative.Proofs.AxiomAudit LeanNative.Tests.AxiomConeTests lean-native`.
  From the signer run `bash plugins/bao1x/offline/prepare_fixed.sh --proof`
  with the LLVM and Unicorn prerequisites below. Both Verify modules are
  re-elaborated; imported dependencies use the existing built Lean libraries.
  The extractor checks the pinned ELF digest, symbol placement and executable
  segment mapping. Extraction and loading remain outside the kernel.
- `captureBody` covers `[0x10c0e,0x10e4e)` of the same fixed ELF, 72 LBU/SB
  pairs, not its 48-byte entry or six-byte suffix. For arbitrary request and
  initial scratch, loaded bytes, disjoint mapped input and writable output,
  the local permission model executes 144 steps, produces `capturePublic`,
  preserves the source and all bytes outside the output and preserves
  non-temporary registers. The last load reuses the source pointer. Earlier
  clobber is rejected. `captureWitness` constructs a code-backed state for
  every request with arena at `0x40000` and snapshot at `0x60000`. A changed
  displacement at the field boundary fails validation. All five replay roots
  passed the strict axiom and executable dependency checks. Not Sail memory
  execution, the full symbol, `prepareFixed`, or deployed isolation.
- Carbon `c4ab4efa` event 2047 independently reproduced the source, emulator
  and phase tests through `a298894`. Moved dynamic `matchPublic` and
  `prepareBound` to `Spec.Fast.Verify`; both ELF digests remain unchanged.
  Open: successful provisioned signing must preserve the public fields,
  verification must precede sealing, and the two-buffer shim needs proof and
  invalid-index controls. Phase totals cannot establish event order or detect
  equal-count swaps. This review predates the linked capture proof.

- `39fd408`: `capturePublic_exact` proves that any previous 72-byte buffer
  is replaced by the request snapshot. `reject_staleSnapshot` refutes reuse
  after a final message byte change. `prepareFixed_exact` proves equality of
  the entire returned arena with `prepareBound` on the canonical snapshot.
  `Journal.checkFixedReply_iff` connects local checking to exact field match
  and the existing admitted release relation. Lean 4.36 default build passed
  170 jobs, strict audit 579 declarations including both executable entries,
  and native `reply-kat` passed. This is not a bounded cryptographic verifier.
- Run `bash plugins/bao1x/offline/prepare_fixed.sh` with the same prerequisites
  as `prepare_verify.sh`. Standalone RV32IMAC ELF SHA-256
  `126f0debd781eb206bb99e180dfb60a9b1739645829b4e59fed900ed4ab6c5de`.
  Static stack bytes: capture 0, preparation 16, fill 0. Unicorn protects
  the source during capture and the snapshot during preparation. All 72
  changes and 256 statuses passed full arena, snapshot page and return checks.
  Not a proof of machine execution, hardware isolation, signing order or USB.
  The dynamic `matchPublic` body was unresolved in emitted LLVM. Only the
  fixed path is linked here; the dynamic API remains a host specification.
- Astra `f8ad3fab` event 61 independently passed the snapshot proof through
  `e152e26` and reproduced a mislabeled randomizer accepted by the standalone
  report. The report now checks the pinned per-phase partition as well as
  the histogram. Carbon's follow-up encountered provider unavailability.
  Neither result approves the new two-buffer image.

- `e152e26`: `matchPublic_iff` covers all 72 bytes of the original public
  seed, root and message. `prepareBound_check` proves local verification
  succeeds exactly on matching fields, clean candidate with the specified
  wire bytes and successful original-request verification. `prepareBound_refusal`
  gives complete logical wiping except marker 646 on mismatch or wrong size.
  `reject_skipBinding` refutes bypass on a changed final message byte.
  Snapshot creation is a specification, not a protected target implementation.
  The verifier still uses lists. No claim about physical erasure or USB handoff.
- Lean 4.36 default build passed 170 jobs including `Tests.Reply` (Carbon
  `c4ab4efa` event 1490 flagged its omission). Strict audit passed 569 declarations.
  Native `reply-kat` passed all 72 single-byte substitutions and 71/73-byte
  snapshot refusals. The pinned RV32 replay still tests `prepareVerify` only.
  Astra and Carbon rechecks requested through `e152e26`, not counted as votes.
- `8d5c634`: nine profiler tests passed. The ten-level path copies 180 bytes;
  the last 144 bytes are a separate surrogate copy. Standalone reporting now
  checks the benchmark histogram and rejects omitted whole groups. No timing change.
- The offline `58842f9` Bogota replay stopped before collection (uv 0.13.1
  below 0.13.4, missing cached dependencies). Replayed six scheme controls
  with pinned Python, three accepted and three rejected. No account transition,
  poststate or transaction replay result.

Astra `f8ad3fab` event 27 found no blockers for `c89b399..c3ea7e5`,
rebuilding 162 jobs and auditing 553 declarations. It inspected the mutant
and first-exit changes statically, not via Sail. Later commits excluded.

`847bd68` pre-verification cleanup:

- Kernel-checked: `prepareVerify_at` covers all 65,536 returned arena bytes.
  Clean status preserves `[432,450)`, `[482,536)` and `[23000,28646)` only.
  All other statuses yield only refusal marker 1 at 646. `prepareVerify_release`
  preserves the observable decision under the same independent request.
  `lake build` passed 168 jobs and the strict audit passed 563 declarations.
- Host `reply-kat` also rejects the full-length zeroed candidate with clean
  status and verifies preparation on the public fixture. Run
  `bash plugins/bao1x/offline/prepare_verify.sh` with LLVM 18, sibling
  `lean-native` at `be35201` built and `UNICORN_PYTHON` pointing to Python
  with Unicorn 2.1.4. Two builds matched standalone RV32IMAC ELF SHA-256
  `5cf73a2bdf89e6edba6969d4c4600835781beda0d3c85fcc03894160424ee75c`.
  All 256 status values matched the expected full arena on a nonzero pattern.
  Static stack reports: 16 bytes for preparation, 0 for `__wrap_memset`.
- Not a cryptographic verifier or proof of compiled memory operations.
  No firmware change, input authentication, erasure of copies or silicon claim.

Astra `9be3bf3b` event 34 passed the source-level `adc5c73..e285263`
review and 543-root audit, not linked execution or subsequent revisions.
Regression coverage warning addressed at `3509a68`:

- Kernel-checked: `Tests.MutantsReply` proves verification and cleanup
  obligations for `checkReply` and `sealReply` and refutes skipping either.
  The verification counterexample uses an empty public key and a full-size
  matching buffer. The cleanup counterexample retains a marker at byte 400.
- Executable-reproduced: `lake build reply-kat && .lake/build/bin/reply-kat`
  releases exactly the pinned 5,646-byte signature and checks every other
  arena byte. A last-bit flip with the real public key distinguishes skipped
  verification. A valid reply with retained scratch distinguishes skipped
  cleanup. Bad status, no press and unchanged journal all produce full
  refusal wipes except status. These are host observations, not proofs of
  the concrete cryptographic vector or hardware behavior.
- `lake build` passed 164 jobs. The strict audit passed 557 declarations.

Gemini Carbon `c4ab4efa`, review `adc5c73..e285263` (event 1169, probes
249): independently reproduced the ELF and the 543-root audit, not Sail.
Two-family acceptance remains open. Response:

- Confirmed build coverage defect (executable-reproduced): the restored
  image implementation and spec were absent from the default roots.
  `8f16d94` includes them. `lake build` passed 162 jobs and
  `python3 -B scripts/axiom_audit.py --check` passed 553 declarations.
- Boundary warning (kernel-checked): ideal signatures alone cannot detect
  skipped verification, and reply equality alone cannot detect uncleared
  secrets. `releaseCandidate_iff` covers arbitrary candidates, including
  clean status and full length. `releaseCandidate_invalid` proves zero size
  and complete refusal wipe except the marker. `releaseCandidate_cleanup`
  covers every returned non-reply byte except status, even on success.
  `checkedProvisioned_agrees` compares the observable reply with the existing
  provisioned path under a valid standard key layout. This is not a proof
  that current firmware verifies. The pre-call snapshot, trusted restore,
  zero-heap lowering, erasure of other copies and USB binding remain open.
- Boundary warning (kernel-checked): `e982cc3` adds separate local-model
  first-exit roots for all three symbols with aligned external return links.
  The Sail relation still counts retirements. Changing theta byte 5 to `56`
  (hex) validates as local rotation and is proved incompatible with theta.
  Direct template replay passed the separate axiom and trigger checks using
  the same ELF. The template is not part of the Lake audit.

Offline Ethereum replay `8f3d10f`: `python3 -B scripts/check_frame_hash_vectors.py`
passed five pinned frame vectors, 17 hash mutations, nine malformed controls
and a synthetic signer-size case. No valid signed frame or poststate claim.

`24130ed` extends the standalone replay below to three kernels, ELF SHA-256
`bd4ee2c59c155af5a905c07d8b6bf4a34bdbcbd4c3fb6f0dd26bd72536c9cc1a`.
`thetaResult` covers either half of all 25 lanes with preloaded column
parities. `rejectLocalRotate` rules out using the same half for the carry
by execution determinism. Direct and clean default combined replays passed. Earlier clean full-fetch
and caller-only runs stopped without final receipts; neither counts as a pass.

`53e0a70`: `lake build Spec.Fast.Reply` and the 543-declaration audit passed.
`verifyRegions_exact` connects five arena slices to `LeanKey.verify`.
`Journal.release_complete` relates the modeled release of a candidate to
demo journal admission and reference signing. Mismatched or invalid bytes
give zero reply size and wipe the modeled arena except its failure flag.
This list-based specification does not establish a deployed verifier,
physical storage durability, wire integrity or hardware cleanup.

`lean-native` `252914a` composes evolving-PC generated fetch, decoding,
clocked execution and return in `Bare.Retires`, with C disabled throughout
the composed path. Nine functions, 59 words, ELF SHA-256
`ac3a5e39059adc7febd5df97a1211d8bf943fd862a2a7782c14a99f2f1a7a55a`.
Determinism excludes the wrong-result control. This local relation is not
the whole generated Sail step, trap handling or physical initialization.

With `be35201` and signer `49b7d36`, run from the signer checkout:

```sh
python3 -B scripts/axiom_audit.py --check
bash ../lean-native/scripts/check_rv32_sail_words.sh "${RV32D_MODEL:?}" -- python3 -B scripts/check_word_lanes.py
```

Standalone RV32IM ELF SHA-256
`50cdba613c69df0f5cae87e7d8cd22504ff5b8a3fdbd35b61aa28b3ec2e6d474`.
`chiResult` and `parityResult` cover either half of all 25 `chiF` lanes
and five `col` outputs for arbitrary input buffers. Arguments are already
in registers; unrelated caller registers are arbitrary, link word-aligned.
The checked runs include return, non-temporary preservation and unchanged
local data memory. Direct replay allowed only `propext` and `Quot.sound`.
Not proved: loading the arguments, production loop lowering, acceleration
or deployment. Full clean reference and two-family acceptance remain open.

`7e9df54` [host instrumentation](../receipts/host/signature-cost.md) counts
70,195 of 82,164 signing permutations in FORS and WOTS public-key generation.
These are not silicon timings. [Draft transaction checks](TRANSACTION_TARGET.md)
replayed four accepted and eleven rejected claims, not a transaction.

Outer instruction fetch (`475ccac`, lean-native #258): `Scheduler.Runs`
records actual effects paired with dependent replies. Worker `447bd9d1`
supplied the parameterized scheduler. `Bare.granule` connects its byte
requests to the complete register prefix and the answer from physical
memory. `wideTrace` uses seven PC reads and `splitTrace` nine, with the
original start PC and second granule at PC+2. Both read the same MISA C
bit twice and the pinned Ziccif query returns true. The split example
places `33 45 b5 00` at `0x20002` and fetches `0x00b54533`.

All nine `*_fetch_trace` proofs cover the 59 four-byte groups through
return from nonempty linked symbol images. They prove individual fetches,
not a chained run: the Machine fixture enables C and the existing RV32IM
execution proof uses its own profile. The default gate parameterizes the
unused RVFI handler. A separate 170-job full Fetch build and direct kernel
comparison of both replugged functions passed. The clean `--full-fetch`
script replay is pending. Default replay, both ELF regenerations, 691-job
build and lint passed. The additional fixture-level patched-trigger guard
suggested by Astra passed on replay. Both reviewers passed `f1c5d37` and
received `475ccac`. No new hardware evidence or release approval.

Bare instruction translation (`f1c5d37`, lean-native #258): `Bare.transaction`
composes Astra worker `447bd9d1`'s translation trace with ordered memory
effects. For aligned 2/4-byte reads in the fixture page, 15 unannotated
register responses in Machine mode or 17 in Supervisor/User mode leave
one instruction RAM request at the zero-extended granule address. Lower
modes require `misa = 0x4014112d` and `satp = 0`. The strict proof is
parametric in walk, guest, fault and device handlers. Substituting privilege
for the first `misa` is a local refusal, not an architectural exception.
All nine `*_bare` roots use identity resolution through return. The default
kernel guard checks the pinned `fetch_bytes` declaration extracted with
its required imports and checks translation helpers against imported
originals. The separate `--full-fetch` mode has not yet been validated.
The schedule and starting PC argument remain local. No page walk, CSR
initialization, complete Sail execution or signer claim follows.

Clean default replay passed, including both ELF regenerations at the hash
below, strict roots (`propext`, `Quot.sound`), executable cone, 691-job
build, 1,424 pure and 16 prior LRAT checks and zero lint findings. Astra
replayed through `d0d39dc`, substitute Antigravity Carbon through `76c2955`.
Both received the new head for review. Pi listed no Carbon model.

Generated memory reads (`d0d39dc`, `76c2955`): `Checked.enter` derives
one full-width chunk from the actual PMA response. Astra `447bd9d1`
supplied the loop projection and `singleRead` normalization for arbitrary
effectful permission, MMIO and RAM operations. Reassembling the prefix,
loop and update with the generated device handler gives kernel definitional
equality with the complete `checked_mem_read` function. The strict roots
instead quantify over every device handler. For both schedules, ordered
PMA, PMP, hart and disabled HTIF responses leave one generated instruction
RAM action. A missing high byte stops a word read. With X cleared only in
the PMP response, the generated loop returns a fetch access fault at the
requested physical address without issuing a RAM action.

`MemoryRead.plain` checks the outer `mem_read` projection for acquire,
release and reservation all false. Its proof removes the identity bind,
drops metadata and preserves the fault address. `Checked.link_reader`
reuses the same physical page contract for nine `*_checked` and nine
`*_mem_read` linked roots. The underlying reader is no longer a local
composition of individual memory checks. The register and RAM responder,
address resolution, scheduling and decoder remain explicitly scoped.
Multi-chunk, translation, trap delivery and installed CSR state remain open.
Both families replayed `7028d80`. Astra additionally checked both first-entry
PMP outcomes after PMA denial and a non-executable region shadowing a later
executable region. Clean isolated model builds, both ELF replays at
`ac3a5e39059adc7febd5df97a1211d8bf943fd862a2a7782c14a99f2f1a7a55a`,
strict cone and axiom checks, 691-job builds and lint passed at both new
heads. See the Bare entry for subsequent independent reviews.

Linked PMA (`7028d80`): all nine `*_pma` roots now use the generated
priority check before split planning. An explicit `pma_regions` response
starts with executable `[0x20000, 0x21000)`. A contained aligned fetch
returns `CannotSplit` and granule exponent zero, replacing caller-supplied
attributes. `result_iff` admits exactly the unannotated register read and
immediate success. Removing execute permission alone blocks either width
at the first fixture PC. A crossing word at `0x20ffe` misses the singleton
region, while fetching a word at `0x20002` raises a generated internal
error, not an ordinary returned alignment exception.

Astra `447bd9d1` supplied the PMA projections and region proofs. The
integrated replay checks seven projections against generated definitions
by kernel definitional equality. `fault_priority` proves the ordered raw
reads and returned exception for a PMA error and first-entry PMP response.
The linked reader refuses additional effects rather than delivering traps.
Clean generated model replay, both nine-function ELF replays (`ac3a5e39`),
strict cone and axiom checks, 691-job build and lint passed. Pi listed no
models. Astra `03556b2c` and substitute Antigravity Carbon `581882fc`
confirmed `0c8b900` independently and received `7028d80` for review.
The full generated memory loop, translation, trap delivery, platform
initialization and release quorum remain open.

Linked first-entry PMP (`0c8b900`): the nine linked `*_protected` roots
use a locked executable NAPOT region `[0x20000, 0x21000)`, encoded by
`pmpaddr[0] = 0x81ff` and `pmpcfg[0] = 0x9c`. Each symbol, including
return, fits by kernel reduction. `flat_words` supplies an identity-map
witness for both schedules. Execution permits any qualifying resolution,
hart, privilege and subsequent PMP entries, with a fixed register snapshot,
disabled HTIF, aligned physical requests and no device overlap. This is
not a claim about the configuration of Baochip or the signer image.

Astra `447bd9d1` supplied the first-match and partial-match proofs. The
replay checks `pmpLocked`, `pmpCheckRWX` and `pmpCheck` for definitional
equality with the generated functions. `permits_iff` admits exactly two
configuration reads, one address read and a pure `none`. A later-entry
search is unsupported and fails closed locally. `Protected.revoked_fetch`
compares snapshots differing only in the first configuration byte (`0x98`
instead of `0x9c`): even with identical bytes the initial fetch fails for
both schedules. The generated PMP check also faults on a four-byte request
at `0x20ffe`, where two bytes fit. The 691-job build, lint, isolated model
build and strict replay passed. Both reviewers were asked to check this
head. PMA, fault priority, translation, trap delivery and the complete
generated memory loop remain open. No release quorum.

Linked split plans (`98149e1`): `linked_schedule` transports a configured
reader through the PC-driven execution proof. `Split.linked` runs the
single-chunk check for each request with arbitrary per-request granule and
policy. `upper_aligned` witnesses both schedules. `shifted_return` proves
the distinction at virtual zero, physical `0x20002`: two halfwords decode
the return but the wide read is refused for the splitting policy at granule
zero. The old routed window alone permits this mapping. All nine `*_planned`
roots passed the strict replay. Astra and substitute Carbon independently
replayed through `0759fde`, including the preceding routed window boundary.

Physical split planning (`0759fde`): integrated Astra `447bd9d1`'s aligned
case with local projections instead of editing the imported modules.
`Kernel.isDefEq` checks `access_within`, `allowed_misaligned` and
`split_misaligned` against the originals. The generated `misaligned_order`
is used directly. `Split.planned_response` covers one aligned physical
2- or 4-byte request for arbitrary granule and split policy. The local
adapter checks count, width, first, last and stride before routing it.
`Split.split_denied` checks the different plans for the two policies at
`0x20002` and rejects a two-chunk word. At this revision the split check
was separate. No generated split loop, PMP or PMA proof follows from it.

Linked routing (`d5cb5b9`): all nine `*_routed` roots run the selector at
each physical request. Both schedules share `decodeReads`. `OrdinaryWindow`
excludes 34-bit wrap and any overlap with CLINT or the signature region,
including straddles the generated selector alone would not reject. HTIF
must be disabled; hart ID is arbitrary. `upperMap` witnesses both schedules
by adding 4 GiB to the virtual address. This is a mathematical witness,
not an installed map. The final state, register frame and source result
are checked for every qualifying mapping. A first witness proof pulled in
`Classical.choice`; explicit disjunction branches removed that dependency.
The clean replay retained only `propext` and `Quot.sound` at the new roots.
Physical alignment, address translation and permissions are still separate.
Astra and substitute Carbon independently replayed `3831119`.

Generated routing (`3831119`): the replay now builds `LeanRV32D.Mem` and
the Sail library in scratch storage. It checks the input tree and hashes
both edited trigger files after the parser and width fixes. The proof
dependency walk rejects the two affected trigger declarations. This does
not establish trigger semantics. `instructionRead` uses generated
`read_kind_of_flags`; `reserved_denied` rejects the reservation variant.
`Kernel.isDefEq` checks the reduced `routeQuery` against the generated
`within_mmio_readable` function, including both register reads. A one-byte
CLINT limit change failed that check. The generated selector tests full
containment, not absence of overlap. `route_devices` checks CLINT, hart ID
cutoff, signature and HTIF cases. The metalevel equality check is distinct
from the strictly audited theorems over the projection. No PMP, PMA,
architectural traps or device execution is established.

Local fetch windows (`bffde55`): all nine `*_local_ram` proofs replace
global map agreement with `AtWords` over the scanned body and return. The
runner still obtains each address from PC. `Window` uses four physical bytes
per full word, resolving the upper half separately only for split reads.
`divergent_reads` and `split_window` show split success and wide failure on
the same aligned return, with no globally coherent map. Astra `03556b2c`
independently replayed the head and proved ADD followed by return on four
discontinuous halfwords. Substitute Carbon `581882fc` replayed `44123ed`
and confirmed the three profile fixes and source pin. This is review of
the specified slices, not a signer acceptance gate.

Generated RAM reads (`f4192e1`, `44123ed`): Astra `447bd9d1` supplied the
raw request and little-endian proofs. The integrated version imports
`LeanRV32D.PhysMemInterface` directly. `RamEffect.fetchRead` proves the
34-bit plain instruction request, exact reply for widths 1, 2 and 4, and
`Error.Exit` on denial. `RamFetch.lean` handles the actual raw effect with
a local immutable responder accepting only untagged instruction reads of
2 or 4 bytes. `ram_decode_eq` and `ram_fetched_eq` connect both schedules
to the earlier runner, including missing bytes. All nine `*_ram` roots pass
for either Ziccif setting, with an explicit existence witness and arbitrary
coherent mappings. `split_return` checks JALR at 4094 with a separately
mapped upper half at 4096 and rejects its absence.

The contract requires agreement with a static map at every aligned halfword
and word. Its periodic witness is not a hardware mapping. The scheduler,
plain flags and memory responder are local. This proves interpreted results,
not bus traces, privilege, PMP, MMIO selection, traps or generated `fetch`.
The original `LeanRV32D.Mem` build stopped at `SdtrigConfig.lean:272`.
The scratch build at `3831119` leaves the pinned input unchanged.

Astra and substitute Carbon both independently replayed through `5ba89f3`.
Carbon identified three profile mismatches. At `44123ed`, the replay checks
the enabled Zicbop, Zihintntl and Zihintpause queries by kernel definitional
equality with generated `currentlyEnabled`. Zca and Zicfilp remain profiled.
The two memory-frame roots also enter the stricter executable audit. No
two-family acceptance of the full architectural fetch path is claimed.

Fetch review response (`2df3fea`, `65627b1`): Carbon `581882fc` independently
replayed `3e18fee`, corroborated the toolchain issue and identified gaps in
input pinning and negative coverage. Before building, the replay now checks
195 paths and hashes across the generated model and Sail source trees,
including Lake inputs. Isolated changes to Xlen, ArchSem, the manifest and
the source file set were rejected. This is not a build-cache attestation.
`FetchedResult.agree` uses one loaded mapping and deterministic effects to
refute `wrong_fetched` on the duplicated register.

`decodeAt` now checks PC alignment and the extracted generated `isRVC`
before decoder dispatch. Kernel equality checks restoration of the original
lookup; proofs use the profiled Zca reply. All nine linked leaves passed
again with only `propext` and `Quot.sound`. The replay rejects compressed
input with Zca, and checks a full-width return at PC 2 with both settings.
This is not compressed execution or the actual memory request sequence.
The reviews of `3e18fee` do not cover the new head.

Shared executable bytes (`29aa6f7`): `RV32Memory.liveRun_eq` proves that
recomputing fetch from current data at every local mapped step gives the
same result, including failure, as freezing the initial view. It holds for
arbitrary fuel, initial state and separate ROM. The view requires executable
bytes outside the fixed ordinary read/write mask. The mapped-run frame
theorem preserves them even across successful intervening stores.
`FetchedResult.live` constructs a backing from the image and covers every
such backing for all nine leaves below. At `5ba89f3`, `missing_byte` and
`writable_byte` preclude successful `fetchOne` at every byte position.
This does not model hardware permission enforcement,
concurrent writes, generated Sail memory effects or traps.

Astra `03556b2c` independently replayed `db824ca`, compared 59 linked words,
and checked SUB and SRA fallback boundaries. No blocking finding. The replay
now exports the repository Lean pin across directory changes and checks the
version. Astra also replayed `3e18fee` and checked all four absent-byte
positions and PC wraparound. That review predates the shared-memory proofs.
No release quorum inferred.

Generated decoding and PC-driven execution (`db824ca`, `3e18fee`): all
nine register-only RV32IM leaves in fixture ELF
`ac3a5e39059adc7febd5df97a1211d8bf943fd862a2a7782c14a99f2f1a7a55a`
now check the first 19 ordered matches of generated `encdec_backwards`
through SUB. `linked_decoded` checks exact little-endian bytes for every
word-dependent decoder fallback. `linked_fetched` instead reads the current
Sail PC before each word from an arbitrary fixed `Loaded` map and executes
the decoded constructor through return. No predecoded list is passed to
this runner. The final registers, PC and source value agree with the local
run. The replay rejects a duplicated operand and missing fourth byte;
an invalid RV32 shift falls through the prefix, not a proved trap.

At `3e18fee` the prefix assumed disabled Zicbop, Zihintntl, Zihintpause and
Zicfilp, in addition to the return profile below. The replay checks kernel
definitional equality of the constructive selectors and parameterized prefix
against the extracted original operations. Extraction, immutable map, local
dispatch and scheduling remain boundaries. This does not execute Sail's
architectural memory system or establish the KAX62A configuration.

Profiled Sail return (`100bd31`): `linked_return` composes all nine word
bodies with full-width `jalr x0,x1,0`. For any aligned masked link, the
scheduled effects and local execution from any mapping of the fixture bytes
agree on final registers and PC. Local data stays unchanged. `mask_required`
rejects retaining bit zero for link 5; target 2 takes the alignment exception
path with Zca disabled, not a successful retirement. The effect model does
not handle traps. The replay checks kernel definitional equality against
the generated jump, landing-pad and JALR definitions when the original
extension lookup is substituted. Proofs use an explicit effect-free profile
instead: Zca follows the compressed flag and Zicfilp is off. No proof yet
connects that profile to device configuration or replaces local dispatch
and scheduling with the full Sail machine.

Failure marker, source checkpoints and linked copies (`a7254ce`):
`Spec.Fast.sign_marked` starts with **any** nonzero byte 646, without a
key layout assumption. The actual `randomizerF` may keep the byte or set
it to one on exhaustion. `signF` then has no signed bytes. The checked
reply branch reports length zero and wipes the full arena except for a
one at 646. `layer_checkpoints` separately covers a marked buffer entering
the FORS continuation, either lower layer or the top layer; `wots_marked`
covers counter exhaustion and success for bounded signature destinations.
`refute_seal_on_error` starts with an out-of-range store. Unconditionally
sealing instead of refusing clears the marker and reports length 5646,
not evidence that a signature was produced or that firmware takes this path.

`loaded_pair_failure_frame` derives the first stopped state and preserves
every byte outside the destination without an assumed fault index.
`linked_denied_flag` applies this to the loaded `Fast.copy` fixture when
the destination excludes 646. Denial does not itself write an error flag.
Neither proof covers arbitrary mid-instruction faults, all compiled call
sites, physical trap handling, or key initialization that resets the flag.

Paired-copy permissions (`7a94031`): `linked_pair_failure` checks the
loaded `Fast.copy` body at offset 142. Given a valid cursor, bounded offsets
and a nonempty remainder, failure at the loop budget is equivalent to a
denied visited read or write. At `cd9f572`, `linked_entry_failure` derives
the same equivalence from ABI entry for nonempty bounded arguments with
the arena pointer, without assuming a loop cursor. `loaded_pair_first`
stops before the peeled load or store with unchanged memory. For later
denials `loaded_pair_later` gives the exact sequential prefix. The revised
`no_rollback` copies two bytes from offset 0 to 1 starting at ABI entry.
After 37 steps `[1,2,3]` is `[1,1,3]` at symbol offset 170 before the
denied store. This is the local permission model, not a trap handler,
hardware permission map or assertion about the installed firmware.

Carbon review `b6681117`, event 8902 (`91b0976` / `67116e7`): clean older
runtime replay reproduced. Boundary warning, kernel-checked: a high-word
guard failure reaches offset 44 after six steps even with full permissions;
the next step returns `none`. `none` alone is not a diagnosis. The new
replay checks this distinction, a one-past-end store, valid last-byte load
and store denial, and 120 mutations. `8e93cb1` addressed control and width
conditions separately. The three auxiliary conversion/boxing symbols,
general trap behavior and complete caller coverage remain outside the proof.

PC progression (`15fd020`): `linked_clock` adds the generated four-byte
`nextPC` assignment and `tick_pc` around each locally selected word action.
All nine pre-return PCs and register files agree for arbitrary initial
pending PCs. `wrong_stride` refutes a two-byte advance at `0xfffffffc`.
This checks a scheduled active-hart fragment, not full Sail `step`.

Linked word bodies (`510bd6b`): the nine-symbol offline RV32IM ELF
`ac3a5e39059adc7febd5df97a1211d8bf943fd862a2a7782c14a99f2f1a7a55a`
adds SHA-256 small sigma 0 and a 32-bit Keccak theta correction. For every
initial register file, `RV32Sail.linked` proves the locally decoded body
selects generated Sail actions returning success with the same registers
as the local run before return, including the Lean source result in `a0`.
`wrong_sail` refutes duplicating `a6` for `a7` via action determinism.
The strict replay checks both the source and Sail roots. At this revision
dispatch and return were local. This fixture is not the deployed signer.

RV32 Sail (`b677e48`): lean-native now proves register-state results for
11 generated arithmetic, logic and shift actions. The register-only
interpretation is deterministic and compositional, including `x0` and
aliased operands. The strict replay checks a dependent XOR chain and an OR
counterexample. That initial proof was separate from the word ELF. It starts at the
generated actions, not the decoder, and supplies no Sail PC update or fetch.
See `SPEC_CARDS/RV32_SAIL_WORDS.md` in lean-native for the replay and TCB.

Word ABI (`f8f6f3a`): `rv32_words` checks one to eight curried register
arguments. Seven RV32IM leaves reach an aligned external link with unchanged
data and preserved non-temporaries. The independent eight-input sum rejects
a duplicated `a6` in place of `a7` by an execution counterexample. ELF
`c4cfc074c5b89669b00869cc7fbacf62c4d1fec840af9f73c016a41bba11a4b9`
is a separate offline fixture. No full SHA-256 or Keccak claim.

Standalone runtime (`8e93cb1`): `scripts/check_arena_runtime.py` now derives
RV32IM widths for both symbols. Given an external masked link, authorized
access exits first at step 11. Rejection stays inside at offset 44. Initial
code backing is preserved on success. These claims do not transfer to LTO
callers: empty copies and out-of-range loads can bypass the pointer check.
The standalone index uses two words, unlike the inlined `UInt32` offset.

Carbon review of `51b33d5` also flagged marker aliasing. `linked_flag`
specializes the linked copy result: rejected ranges set byte 646 to one;
accepted copies preserve it if the destination excludes that byte. In
`flag_alias`, copying one zero byte to 646 clears a previously set marker.
`linked_store_flag` also gives the exact marker after `Fast.store`: one for
invalid offsets, the supplied low byte at 646, unchanged everywhere else.
Run `python3 -B scripts/check_arena_copy.py` and
`python3 -B scripts/check_arena_lookup.py`. This is a caller obligation,
not evidence of a reachable signer failure or a change to the live image.

Carbon review follow-up (`4a15f8b` in lean-native): `reject_denied` and
`reject_wrong_base` distinguish the invalid-range flag permission failure
from reaching byte offset 236 without executing it. `linked_all` preserves
the caller frame and, when initially present, code backing. Fresh source
elaboration and module identity checks now cover all three Work replays.
The copy replay changes bit zero at each of 238 byte positions: 164 are
rejected and 74 off-path changes pass both schedule checks. Two additional
operand mutants refute the actual source and destination rejection branches.
The ABS test arena, loading, first exit and ISA fidelity remain separate.

Follow the [verified signer execution plan](VERIFIED_SIGNER_PLAN.md) for new
work. Preserve the software-only PC-level results below as historical evidence.
Compiler PR #258 at `4b5090f` proves `RV32WriteLoop.source_correct` for
dynamic descending copy and XOR. `Placed.prefix_execution` needs only the
count-byte prefixes mapped and disjoint, retains the frame and relates
the result to the original unsliced Lean call. The six linked entries
include two source operand orders, not two observed machine XOR orders.
`write_failure`
characterizes denied permissions and `partial_run` gives the memory after each
permitted iteration. This is not transactional rollback. At `75619d3`,
`Placed.arena_execution` proves a whole-array update for interior pointers.
At `aef36c5`, `RV32ArenaGuard.Placed.uget` and `.uset` cover the standalone
checked helper schedules replayed by `python3 -B scripts/check_arena_runtime.py`.
At `d1ce9f8`, `python3 -B scripts/check_arena_lookup.py` checks the linked
`Fast.load` definition with the runtime inlined, including out-of-range
fallback and an unchanged memory frame. At `72ae3ea`, the same replay checks
`Fast.store` for all offsets, including error-flag placement and the exact
single-byte frame. A valid store can itself target byte 646; no sticky-flag
policy follows. At `b08f956`, `copy_source` links
`Fast.copyLoop` to a flat-memory recurrence with forward aliasing semantics.
At `898b2b9`, `linked_copy` closes the machine loop from entry through return
for valid ranges on that separate Work link. It requires no intermediate
register invariant from the caller. For `n` remaining bytes the machine
model runs 2 steps at zero, 22 at one and `29 + 12 * (n - 1)` otherwise.
At `07c3637`, `python3 -B scripts/check_arena_copy.py` rebuilds a different
link exporting the outer caller. `RV32RangeGuard.accepts_iff` proves its
subtraction guard equivalent to natural bounds. `linked_reject` proves the
single flag update on invalid input and `linked_empty` proves no change on
valid empty input. At `f645701`, `linked_pair` covers the nonempty loop body
from an established cursor up to the exit jump. At `51b33d5`, the new
`linked_all` discharges that invariant from entry and combines all ranges
on the same link. The paired schedule takes 27 instructions for one byte
and `32 + 11 * (length - 1)` for longer copies. These are not silicon timings.
Permission faults and the live firmware link remain open. The older
separated descending XOR validator still requires the
supported load order; Carbon reproduced rejection of the unhoisted variant.
At `046ff83`, `python3 -B scripts/check_arena_word.py` proves the source
effect of `Fast.put32` and checks three concrete linked executions. Starting
at 0xffffffff with word 0x12345678 sets byte 646 to one, then writes 0x34,
0x56 and 0x78 to offsets zero through two on the zeroed fixture. This is
not a claim that signer call sites use wrapping offsets. At `6c0e19f`, the
same replay validates `linked_word` for arbitrary inputs, not just witnesses.
The symbolic scanner also proves ordinary and reduced RV32 packet entries
without an arena policy. Actual signer caller bounds remain separate.
At `91b0976`, `Placed.failure`, `uget_outcome`, `uset_outcome` and the
rejection corollaries cover standalone helper permissions and exact states.
The runtime replay includes last-byte access with minimal permissions and
both high-word mutants. These claims do not transfer to inlined accesses.
At `e4b05f7`, `RV32PairSource.Recurrence.represents` treats overlapping
descending `USize` operations on one array. `RV32PairWindow.loaded_run`
and `indices` separately establish count and address arithmetic on linked
RV32IM test ELF `a55a6ebfb128e23cb7cede7b7d0f033f8c9cbed45ca9b67b89d08e57b9ca0f22`.
`b1713a8` connects valid entry to the first window, proves empty return
and shows a nonempty wrong-base call reaches the final word without
executing it. At `ba7e899`, `RV32PairIteration.linked` proves execution
from ABI entry through masked return for both ordinary and reduced symbols
of `Arena.copy` and `Arena.xorBytes`. It derives the single-step iteration
law from the accepted bytes and models overlap as descending sequential
updates. Assumptions: represented 64 KiB arena, correct paired arguments,
bounded slices, visited permissions and loaded code. It preserves registers
outside the temporary set, memory outside the destination, and code backing
if supplied. This is not a denied-access, first-exit, loader or Sail theorem.
Replay rejects 228 targeted mutations. For `[1,2,3]` and a two-byte transfer
from offset 1 to 0, the linked copy produces `[3,3,3]`; XOR yields `[0,1,3]`
and the first-iteration OR mutant yields `[2,3,3]`. Independent review of
this revision is pending. Astra passed the earlier bounded `Fast.copyLoop`
at `898b2b9` and `25b2c77`, including 14 independent boundary probes.
The independent
[host cost replay](../receipts/host/signature-cost.md) checks the public capture,
not the authorization path or silicon clocks.

**Acceptance question:** for every permitted input trace, does the installed
image emit only the authorized scheme result and consume each attempt before
signing, including failures, cancellation and reset? Not established yet.

```text
Upstream Lean scheme ------- local Lean reference
                                  | keyed_sign
Host -> framing -> policy -> fixed-buffer signer -> gated reply
                       |          |
                durable ticket    ... native validation ... RV32 image
                       |                                       |
                  storage HAL                          boot and USB HAL
                       +------------- KAX62A ------------------+
```

The diagram shows the intended flow. Dots mark open refinement steps, not
trusted equivalences. The USB host cannot supply a trusted confirmation.

## Checked connections

* [Upstream](../verification/UpstreamDevice.lean): `keyed_sign_upstream` proves
  equality of the entire optional output for every input arena against the
  imported `Scheme.Spec.keygen` and `sign` with `b=10`. Forward queries use
  Keccak-f; other deterministic oracle answers are arbitrary. This is functional
  agreement, not the random-permutation security theorem.
* [Arena](../verification/Arena.lean): `enters_iff` characterizes the gate by
  message, length, press, coherent counters, remaining budget and exact updated
  pair. `entire_arena` determines all 65,536 final bytes from the authorized
  result or refusal. Neither intermediate memory nor real DMA is covered.
* [Trace](../verification/UpstreamTrace.lean): even for malformed inputs,
  equal authorized disclosure traces imply equal final arena snapshots. Each
  loaded call must have the provisioned seed and the packet's message. A cut
  before a call is distinguishable from a completed refusal. The attempt
  bound separately requires a faithful serialized history without rollback.
* [Signer](../Spec/Fast/Sign.lean): all initial arenas, local key generation,
  full success bytes or bounded failure. The journal release result concerns
  the fixed demo message after an acknowledged reservation, not arbitrary
  user approval. Python comparison is independent testing, not a proof.
* [Journal selector](../verification/RV32Target.lean): under the partial
  RV32 model, the linked leaf returns the Lean slot choice for every input
  pair. Replacing that slot gives the maximum of the old high water mark and
  the ticket. This is not a storage write or a durability theorem.
* [Journal acknowledgement](../verification/RV32Acknowledge.lean): all five
  input words, both paths of the 56 linked bytes, return address and preservation
  outside a0 through a5. `selected_torn_result` connects the two leaves given
  the caller's register handoff, coherent readback and an intact peer. Neither
  storage nor the intervening caller is modeled by these register transitions.
* [Linked decision](../verification/RV32Decision.lean): `decision` covers all
  initial counter pairs. Given a represented input, accessible separated
  stack and permitted arena, the modeled machine executes from `completeDemo`
  either to `keygenF` with the original input and link `0x60073ed6`, or to
  the caller with exactly the refusal arena and restored ABI. The choice
  agrees with `Authorized`. This describes the two stopping states, not all
  intermediate observations. The caller must supply a safe return address.
* [Keygen prefix](../verification/RV32AddressEntry.lean): `address_entry`
  extends the accepted path through the first 66 bytes of `keygenF`. It
  reaches `address` with arguments `(store input 646 0) 0 0 9 0 0 0`,
  accounting for four more saved words and the checked runtime call.
* [Address tree field](../verification/RV32TreeDomain.lean): the linked
  stores always zero byte 723. They implement the two Lean `put32` writes
  for tree indices below `2^24`, not for arbitrary `UInt32`. The source
  tree expressions meet the bound.
* [Address return](../verification/RV32Address.lean): `refines` covers the
  complete function for bounded trees. `first_call` uses `address_entry`'s
  successful state to discharge the bound, returning at `0x60070872` with
  the exact source arena and caller ABI. The nine spilled words remain in
  memory. Other call sites still need their own argument proofs.
* [First sponge call](../verification/RV32KeygenSponge.lean): `enter` links
  the address call, domain initialization and seed copy to the first
  `sponge` entry at `0x60064dd6`. The represented arena and arguments match
  the first hash in `keygenF`. The callee has not yet executed at this PC.
* [First block](../verification/RV32FirstBlock.lean): `dispatch` starts at
  `completeDemo` for arbitrary represented arenas and initial counters. It
  reaches either the exact refusal return or the first `xorLanes` call at
  `0x600640ee`. The accepted path includes the 80-byte sponge frame, 199
  runtime calls, the checked `__wrap_memset` loop and the short-input branch.
  The resulting arena agrees byte for byte with `zeroF` on the prepared input.
* [First lane](../verification/RV32FirstLane.lean): `dispatch` extends that
  path through the 176-byte frame, active-lane and pointer branches, index
  shift and first byte load. At `0x60064146` the loaded value is zero and
  the entire arena is unchanged.
* [State read](../verification/RV32StateRead.lean): starting at `0x60064138`
  with any active lane index, arena base and safe stack, the linked code
  loads all eight state bytes. The eight stack words reconstruct `Fast.ld`
  for arbitrary represented data. [Dispatcher composition](../verification/RV32LaneDispatch.lean)
  establishes the path to `0x60064212` for the first lane. `StateRead.live`
  identifies the region, final-block flag and byte offsets for the next step.
* [Input read](../verification/RV32EightBytes.lean): the authorized path
  reaches `0x60064494` with the first eight keygen hash bytes in `s5`,
  `sp + 8`, `sp + 12`, `s0`, `sp + 4`, `s1`, `a6` and `a0`.
  The three stack locations hold words. `EightBytes.operands` proves that
  the two little-endian reconstructions equal `Fast.ld` and `Fast.lw`.
  This statement projects the operands from machine state before packing.
  The [offsets](../verification/RV32InputOffsets.lean) and [index and length](../verification/RV32PaddingIndex.lean)
  follow from earlier execution, not caller assertions.
  [The first padding step](../verification/RV32PadValue.lean) reaches `0x600644ac`
  with `a1` equal to `Fast.inB` at position zero. The length is 72, so the
  domain mask here is zero regardless of the word at `sp + 48`.
  [Padding identities](../verification/RV32Padding.lean) separately cover
  arbitrary tags, domain positions and the terminal bit at position 135.
  [Packing](../verification/RV32PackValue.lean) validates 61 assignments
  against the linked instructions. [XOR](../verification/RV32XorValue.lean)
  validates the jump and 24 further assignments. At `0x600646ba`, `s0` and
  `s6` are the low and high halves of `Fast.ld ^^^ Fast.lw` for lane zero.
  The arena is still unchanged. The block validator in lean-native checks
  instruction widths, register operands and stack reads. The separate
  LeanKey proofs connect its register fold to the source expression.
  From the lane index step with the sample stack, `linkedInputRead` covers
  every active lane, any represented arena and any final-block region.
  Its first two bytes match `Fast.rdz`, including zero at and beyond the region end.
  At offset 72 the SHAKE domain byte is still pending. Five load sites share
  a [bounds and value proof](../verification/RV32RegionValue.lean). Separate
  [third](../verification/RV32ThirdRead.lean) and [fourth and fifth](../verification/RV32MoreReads.lean)
  proofs also cover zero fill given their entry registers and stack permissions.
  `check_upstream.sh --rv32` specializes the dispatcher to the ELF fetch witness.
  This still trusts extraction, loading and the partial RV32 model.
* [First lane stores](../verification/RV32WriteLane.lean): each of the eight
  byte destinations follows from a prior stack spill. The 86 instructions
  update exactly the bytes specified by `Fast.st`, leave the pointer words
  intact and reach `0x60064760`. [Loop entry](../verification/RV32LoopEntry.lean)
  then reaches `0x60064942` with one lane complete, 16 left, a 72-byte input,
  final-block flag 1 and tag 31. The index, tag and pointers are derived,
  not supplied by the caller.
* [Loop reads](../verification/RV32LoopRead.lean): another 88 steps reach
  `0x600649e8` with the eight state bytes in three registers and five stack
  words. This preserves the entire arena, not the stack. For any loop entry
  satisfying the invariant, [region bounds](../verification/RV32LoopRegion.lean)
  put lanes 1 through 8 wholly inside the 72-byte input and lanes 9 through
  16 wholly outside. [Zero fill](../verification/RV32LoopOutside.lean) proves
  the latter path to `0x6006479c` in 32 steps, **before** domain and terminal
  padding. The [in-range path](../verification/RV32LoopInside.lean) takes
  161 steps and reads all eight input bytes, with no stack aliasing.
* [Absorption loop](../verification/RV32Loop.lean): induction over the
  remaining lanes checks the padding, packing, XOR, all eight stores and
  the back edge. From lane 1, eight iterations take 428 instructions each
  and eight take 299 each. The [return](../verification/RV32Absorbed.lean)
  recovers the saved link and arena pointer and reaches `0x600657e0` with
  the exact `xorLanes` output. This covers the 72-byte keygen input, not
  every caller or input length. It does not establish a general ABI theorem.
* [Permutation entry](../verification/RV32RoundsEntry.lean): the linked call
  reaches `0x6006244e` with round zero. The first 16 instructions save 13
  registers in the same words as the previous absorption frame and reach
  `0x6006248e`. No additional stack permissions are needed for these saves.
* [Guard](../verification/RV32RoundBegin.lean) and [first lane](../verification/RV32RoundsLane.lean):
  with the full 432-byte frame accessible and above the arena, the constants,
  pointer check, runtime calls and eight byte loads reach `0x60062642`.
  Stack offsets 368 and 364 contain the low and high halves of `Fast.ld`
  for lane zero. The low spill cannot alias the final byte load.
* [Column four](../verification/RV32RoundsColumn.lean): a 43-step word
  proof applied ten times establishes that stack pairs recover lanes 4, 9,
  14, 19 and 24 at `0x60062976`. The proof checks that a later store cannot
  change an earlier word.
* [Column one](../verification/RV32ThetaParity.lean) and [first theta write](../verification/RV32ThetaWrite.lean):
  the modeled path spills 27 bytes, recovers the saved arena pointer, and
  computes `rotF (col buf 1 ...) 1`. It combines this with lane zero and
  column four, then stores all eight bytes of scratch lane 25. At `0x60062e5a`
  the entire arena represents the first `trp` update.
* [Loop invariant](../verification/RV32PiLoop.lean): the entry at `0x60062f34`
  relates the live counters to the lane, preserves four required stack words
  and represents the whole arena. [First read](../verification/RV32PiFirst.lean)
  establishes the pointer invariant and spills the lane's first byte at 368.
* [Rotation inputs](../verification/RV32RhoSweep.lean): 87 reads after the first
  spill have the specified lane and adjacent-column addresses for every lane
  1 through 24 given its live pointer invariant. The 872-step sweep preserves
  the arena, first spill, multiplier word and table pointer.
* [Rotation dispatch](../verification/RV32PiDispatch.lean) covers 22 table
  targets and both fallback lanes. It requires a nonwritable table; the
  sample RAM map satisfies this. [Operand recovery](../verification/RV32PiWindow.lean)
  uses 84 stack words and four registers. The [byte mapping](../verification/RV32PiView.lean)
  relates this layout to the current lane and its two neighboring columns.
* [Rotation](../verification/RV32PiAllRotations.lean) relates the conditional
  half swap and paired RV32 shifts to `rotF` for arbitrary input words and
  every nonzero lane. [Store and backedge](../verification/RV32PiSave.lean)
  write the eight bytes at `25 + piDst i` and reload the next counters.
* [Loop induction](../verification/RV32PiSweep.lean): `refines` covers all
  remaining iterations from any established loop entry. Together with the
  first lane, `linkedDispatch` reaches `0x60063910` with the full arena of
  the first `trp`.
* [First chi lane](../verification/RV32ChiWrite.lean): 272 modeled instructions
  read and combine scratch lanes 25, 26 and 27. Another 90 write lane zero
  and spill five words. The resulting arena matches the first `chiF` update.
* [Chi loop](../verification/RV32ChiSweep.lean): each remaining lane takes
  381 modeled instructions. The proof covers neighbor wraparound, both
  32-bit halves, the intervening stack spills, all eight stores and the
  backedge. At `0x60063f14` the arena represents `chiF scratch 0`. The
  [five saved words](../verification/RV32ChiSpills.lean) still encode lane
  zero and its shifts.
* [Iota](../verification/RV32Iota.lean): the second read-only jump table
  at `0x600743ac` has 22 checked entries. The dispatch proof also covers
  the fallback paths for rounds 22 and 23. The [byte proof](../verification/RV32IotaValue.lean)
  explains why four output bytes can reuse pre-XOR operands. The linked
  [permutation](../verification/RV32Permutation.lean) derives the counter and
  constants from setup and carries them across all 24 rounds. Each iteration
  preserves the saved caller words. The [return](../verification/RV32RoundsExit.lean)
  restores the stack pointer and 13 saved registers (ra, s0 through s11),
  returns the arena pointer and reaches the masked caller address. This is
  not a frame theorem for arbitrary surrounding memory or gp and tp.
* [Squeeze](../verification/RV32SqueezeFull.lean): the xor and permutation
  returns restore the destination and length. For each output byte,
  [loads](../verification/RV32SqueezeState.lean) read the aligned lane,
  [packing](../verification/RV32SqueezeByte.lean) selects `Fast.sb` on
  either side of the signed branch and the store implements `Fast.wr`.
  The output index and position within the 136-byte rate are independent.
  [At a boundary](../verification/RV32SqueezeRestart.lean), the linked code
  either exits or calls the 24-round permutation with narrower write access
  to protect the three live stack words. `refines` covers all positive
  destination lengths that fit a `Region`, given the stated machine layout.
  This does not generalize the input path beyond domain 31 and `(700,72)`.
* [Sponge return](../verification/RV32SpongeScope.lean): `linkedScoped`
  excludes the caller's save area from inner writes, then widens permissions
  under a read-only ROM condition. The 16-step epilogue restores the stack
  pointer, ra and s0 through s11 and returns to `0x60070dd8` with the exact arena.
* [Source continuation](../verification/RV32LaneResume.lean): `snapshot` reads
  the 65,536 arena bytes of a modeled memory, not the original Lean input.
  `linkedScoped` proves that on the authorized branch, `LaneResume.afterSqueeze`
  on the snapshot at `0x60070dd8` produces `keygenF input`. It starts with
  tree construction and finishes key generation in Lean, not in the ISA model.
* [Leaf entry](../verification/RV32LeavesAll.lean): 43 instructions set
  up the loop. Each iteration constructs the type-5 address for layer 2,
  tree zero and its own index. The address routine cannot write the leaf frame.
  [Seed expansion](../verification/RV32LeafExpand.lean) follows with a
  576-step copy from 400 to 740, an eight-instruction call and 2,450 steps
  clearing lanes and entering `xorLanes`. The source and destination pairs
  are `(700,72)` and `(3240,648)`. `linkedShortSponge` covers the same
  absorb and permutation as the first call, followed by four more
  permutations and 648 writes. `LeafExpand.run` reaches `0x6006a2c0`
  with the exact arena. The stack layout witness is an address calculation,
  not a replacement of live registers with fixture values.
* [WOTS entry](../verification/RV32WotsEntry.lean): another address call
  selects type zero. Public-key mode saves the bound 15 on the stack.
  [Index encoding](../verification/RV32WotsIndex.lean) covers indices below
  36. [First byte](../verification/RV32WotsHead.lean) connects index zero
  to the copy from 3240 to 740 at `0x600661c0`.
* [First chain call](../verification/RV32WotsWindow.lean): nine stack
  pointers and eight register pointers complete the copy to `[740,758)`.
  The loop bound comes from `sp + 72`, not an assumed return value.
  [Chain entry](../verification/RV32ChainEntry.lean) saves 12 words below
  the WOTS frame. [Chain hash](../verification/RV32ChainHash.lean) writes
  the step in big-endian order at 736 and calls `sponge` at `0x60064dd6`
  with domain 1, source `(700,58)` and destination `(740,18)`.
* [Chain return](../verification/RV32ChainLoop.lean): `linkedDispatch`
  discharges the inner sponge execution premise for every step. The 58-byte
  input ends two bytes into lane seven. The proof follows that partial read,
  zero fill, domain and padding, 24 rounds and 18-byte squeeze. Induction
  takes chain zero through all 15 hashes to `0x6006646e`, restoring the
  caller's saved registers and preserving bytes at and above `0x611fff00`.
* [Copy-back](../verification/RV32WotsBack.lean): `ChainLoop.refines` now
  gives the exact `chainF` arena and masked return PC independently of the
  caller's keygen continuation. After the first call, 340 instructions
  transfer the 18 bytes to `[3240,3258)` using the preserved pointers.
  The resulting arena at `0x600666f8` resumes `wotsChains` at index 1.
* [Remaining public chains](../verification/RV32WotsComplete.lean): induction
  on the remaining chain count covers the guarded input reads, 15 hashes
  per chain and guarded copy-back. `WotsComplete.run` supplies the copy-back
  proof and `linkedDispatch` supplies the linked chain execution.
  `WotsComplete.call` restores the actual entry frame and resumes at
  `0x6006a2e2` with all 36 results for any represented input. Signing chains
  with message-dependent lengths are outside this result.
* [Leaf hash input](../verification/RV32LeafBody.lean): the next address
  and 40-byte copy complete the 688-byte region at offset 3200.
  [WholeCall.enter](../verification/RV32WholeCall.lean) clears the sponge
  state and reaches `0x600640ee` with offset zero and final flag clear.
* [Full-block lane zero](../verification/RV32WholeStore.lean): 414 steps
  reach `0x60064760` with the represented arena updated by exactly one
  `st` of `ld` XOR `lw`. The read and store lemmas allow any represented
  input, including a nonzero state from a preceding permutation, at each
  of the five block offsets.
* [Full blocks](../verification/RV32FullBlocks.lean): `linkedDispatch`
  executes the 17 lane updates and 24 permutation rounds at offsets 0,
  136, 272, 408 and 544. It reaches the final call at `0x600640ee`
  with offset 680, final flag set and return address `0x600657e0`.
* [Residual absorb](../verification/RV32ResidualReturn.lean): 5,303 steps
  XOR the final eight bytes and padding, then the model executes the last
  permutation. [LeafDigest.advance](../verification/RV32LeafDigest.lean)
  squeezes 18 bytes and returns at `0x6006a814` with the exact source
  sponge result, saved registers and stack pointer.
* [All leaves](../verification/RV32LeavesLoop.lean): `LeafBody.run`
  supplies the indexed iteration to `LeavesAll.run`. Each back edge
  increments x25 by one and x21 by 18. The last destination ends at 47080
  exclusive. The epilogue restores the caller at `0x60070df0`.
  [LevelsEntry.advance](../verification/RV32LevelsEntry.lean) takes 28
  instructions to `0x600695f4`, preserving the exact `leavesF` arena.
* [Parent loop](../verification/RV32ParentLoop.lean): each iteration
  stores the big-endian index, copies two children and hashes the 76-byte
  input with domain 1. The four-byte partial lane uses the linked
  [boundary path](../verification/RV32ParentBoundary.lean). The
  [range proof](../verification/RV32LevelRange.lean) separates the unread
  children from the next row and discharges both unsigned guards.
* [Ten levels](../verification/RV32LevelsAll.lean): the linked dispatcher
  now executes `levelsF`, including all 1,023 parents, copies `[65476,65494)`
  to `[610,628)` and returns at `0x60070e06`.
* [Root extension](../verification/RV32ExtendAll.lean): starting there,
  the model expands 32 seed bytes into 144 bytes, executes eight indexed
  pair hashes, copies the extended root to offset 482 and returns at
  `0x60073ed6`. [Signer entry](../verification/RV32SignerEntry.lean) uses
  `keygen_spec` to discharge the success guard at offset 646. After 17 more
  instructions `linkedDispatch` reaches `0x6006a83a` with the exact
  `keygenF input` arena, link `0x60073fec`, saved finish frame, arena
  pointers and registers x20 through x27. This path does not yet establish
  preservation of `gp` and `tp` required by the general return contract.
* [Crypto returns](../verification/RV32CryptoReturn.lean): `resume` starts
  at either return site with the callee's represented output, correct arena
  pointers, saved words and live registers. Any nonzero flag returns the
  exact `refuseDemo` arena. A zero flag transfers to `signF` or, after the
  stack pop, `sealReply`. The signing body has not been proved to reach
  its return state.
* [Linked release](../verification/RV32Release.lean): `release` takes the
  represented `signF` output and live frame at `0x60073fec` to the masked
  caller return address. On success the [scrubber](../verification/RV32Seal.lean)
  retains only bytes `[23000,28646)`. Failure returns only the error flag.
  The result covers all 65,536 arena bytes and caller ABI, not whether
  those retained bytes are an authorized signature. The saved stack words
  remain in memory. Step counts distinguish success from failure.
* [Denied calls](../verification/RV32Denied.lean): `Reject.returned` joins
  invalid counters, scalar failure, message mismatch and bad tickets. The
  final data map includes the actual stack saves. Neither register scrubbing
  nor erasure of the saved stack bytes follows from arena cleanup.
* [Complete call frame](../verification/RV32Complete.lean): `refusal` and
  `handoff` start at the actual `completeDemo` entry. Both paths save and
  reload `ra`, `s0` and `s1`, restore `sp`, and preserve `gp`, `tp` and
  `s2` through `s11`. Invalid slot pairs return via `ra` with bit zero cleared.
  Coherent pairs reach the linked `finishDemo` entry with intact input bytes
  and the source arguments, including a possibly zero ticket. The remainder
  still uses a Lean continuation. The stack must be accessible and separated
  from the arena. The three saved words remain in memory after return.
* [Linked authorization](../verification/RV32Authorized.lean): `Message.checked`
  runs from the dispatcher entry on coherent slots through scalar admission,
  up to 36 runtime calls and byte comparisons, and the ticket branch on a
  complete match. It reaches `0x60073ec4` iff `Upstream.Authorized` holds for
  the initial arena and register arguments. The three rejection exits are
  distinct. The proof stops before key generation or the corresponding wipes.
* [Scalar admission](../verification/RV32CheckedAdmission.lean): `checked`
  continues from `completeDemo` through the five saves in `finishDemo` and
  all three scalar tests. Only length 36, button word 1 and a recovered count
  below 340000 reach the message-check path. This proves neither the origin
  of the button word nor durable charging. The arena remains intact.
* [Inline dispatch](../verification/RV32Dispatch.lean): `checked_dispatch`
  starts after the prologue, checks the [coherence gate](../verification/RV32Coherent.lean)
  for every pair of words and reaches the refusal entry or executes the inlined
  acknowledgement. The accepted path preserves the buffer pointer and connects
  to the upstream result using a Lean `finishDemo` continuation.
* [Refusal path](../verification/RV32Wipe.lean): `checked_refusal` takes
  invalid journal slots and the correct arena pointer after the prologue.
  It runs the gate, runtime calls and byte stores up to the epilogue. Every
  arena byte equals `visibleByte none` and all other data bytes are unchanged.
  This assumes ordinary writable RAM, immutable separate instruction fetch
  and uninterrupted execution. It does not cover spills or other refusal paths.
* [Protocol](../Spec/Protocol.lean): the abstract trace model and its
  [review](../receipts/quorum/gate-Q1-protocol.md) do not certify every
  observable behavior of a concrete device.
* [Sail values](../verification/SailValues.lean): generated RV32 unsigned
  comparison and zero-extended SLTU values agree for all input words. Checked
  actions also cover ANDI, SLTIU and logical immediate shifts, including the
  compressed shift expansions. MUL and MULHU register actions agree on all
  operands. C.LW covers all 2,048 field combinations and expansion, not LOAD
  effects. The
  branch PC lemma checks the choice of displacement against these predicates,
  not the full Sail step. See [generation changes](../receipts/sail/README.md).

## Trust still to eliminate

1. Reconcile upstream's final verifier equality with the restricted axiom
   policy. The upstream verifier itself imports `Classical.choice`; the checked
   release theorem uses upstream signing and the local constructive verifier.
   Upstream PR 100 changes only the final byte-list comparison in the
   scheme and its proof twin to `decide (M = root)`, with a corresponding
   digest lemma. This removed `Classical.choice` from the verifier and allowed
   the [full release comparison](../verification/UpstreamRelease.lean) in an
   isolated build (`check_upstream.sh --constructive-verifier`). The candidate is not the
   pinned scheme. Do not count it as acceptance against the current pin.
2. Relate instruction decode and transitions to generated RV32 Sail, including
   compressed returns. Establish the fetch mapping from the final image and
   the outer caller ABI, including `gp` and `tp` preservation. Cover alternate
   paths at `0x600643d8`, `0x600642c6`, `0x60064448` and `0x60064492`, lane
   absorption, permutation, squeeze and tree construction. Connect `signF`
   to its return. Cover
   verification, internal failures and the remaining runtime.
   Account for stack residues and all loads
   and stores, including accesses outside the arena.
3. Compose transport, confirmation, cancellation and output proofs with the
   exact running code. Audit errors, partial transfers and diagnostics. Specify
   which trace observations are declassified, including failure signals.
4. Bind reservations to a key and a non-rollback durable store. Charge repeats
   and failed attempts before work. Check torn writes, reboot, exhaustion at
   340,000 and fail-closed recovery. The RAM layout fixture cannot enforce this.
5. Establish safe boot and trusted confirmation on the identified board.
   Repeat independent verification, power interruption and resource measurements
   on the exact reviewed image. Reopen the blocked Q2 review and require two
   independent families on the final implementation and clean reproduction.

Even after software refinement, cryptographic assumptions, device conformity,
physical isolation, entropy, debug access, timing, power, EM and faults require
separate treatment. Output confinement alone implies neither unforgeability
nor side-channel resistance.

See [host evidence](../receipts/host/progress.md) for reproduction and
[board evidence](../receipts/dabao-identification.md) for the staging boundary.
