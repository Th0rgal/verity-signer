# Offline signer regression

`run.sh` emits eleven `LeanKey/Fast` modules including the signer, links a freestanding
RV32IMAC image and runs selected functions in Unicorn. This is not a boot image.
It checks the local `evm/sphincs.py` against `refs/lean-sphincs/SHA256SUMS`
and uses its `chain` function, not a host build of the Lean implementation.

## Host-only resident MSG candidate

Run `python3 -B offline/test_sce_chain.py -v` from `plugins/bao1x`. The test
builds `sce_chain.c` in a temporary directory with `LEANKEY_OFFLINE_SCE_CHAIN`.
It uses public inputs and the pinned Python permutation behind word callbacks,
not MMIO. No firmware link step selects this code.

The candidate returns the updated 58-byte `Fast.chainF` region, not the
200-byte scratch state expected by `sce_permute`. Each nonempty chain stages
all 50 MSG words once. Later steps rewrite logical words 9 through 14
(step, value and suffix). Each step reads five HOUT words and keeps 18 bytes.
This requires exclusive ownership and MSG retention across starts within a
chain. The clobber control demonstrates incorrect output without retention.
Failures leave the region unchanged. The caller must abandon a failed engine.

For 15 steps the host checks 134 writes and 75 reads, versus 750 of each
for full transfers in `hal/sce.c`: 836 versus 6,000 payload bytes. This
excludes setup registers, polls and cleanup. It does not establish hardware
retention, bus traffic, signer integration or elapsed time.

From the repository root, run `lean -DwarningAsError=true verification/ResidentTemplate.lean`.
`all_steps` proves equality of the logical input traces and final regions
for any permutation if `Retains` holds outside the six rewritten words.
`lost_padding_changes_second_input` shows why retaining word 33 matters.
This does not prove the C implementation, swapped MMIO addresses or cleanup.

## Offline fast-SCE full-signer candidate

Run `bash plugins/bao1x/offline/sce_fast_probe.sh`,
`python3 -B plugins/bao1x/offline/test_sce_fast.py -v`, and
`python3 -B plugins/bao1x/offline/bench_sce_fast.py` from the repository root
with `PYTHONPATH` pointing to `unicorn`. The candidate lives in isolated
`hal/sce_fast*` and `offline/sce_fast*` files without touching the pinned
`hal/sce.c` baseline or `measure_sce_transfers.py` inputs. It links a
freestanding 0-heap RV32IMAC `sign.elf` (static `.su` frames at most 512 bytes)
combining resident WOTS+ chain, FORS leaf, FORS parent, and counter-search
templates with word-aligned multi-block sponge staging and explicit boot-KAT
retention plus zeroization failure latching (`sce_fast_poison`).

`verification/FastSceEquiv.lean` checks word-level equivalence between the
resident FORS leaf, FORS parent, and counter-search templates and freshly
staged 200-byte permutations under `Retains6`, `Retains10`, and `Retains2`,
proves that passing `bootRetentionCheck` establishes those retention predicates
modulo per-trace 18-byte readout collision-freeness (`NoBootCollision` in
`bootCheck_sound`, witnessed non-vacuously on a compressing 200-to-18-byte
readout by `bootCheck_sound_nonvacuous`), and refutes three clobber/off-by-one
mutants under `{propext, Quot.sound}` only. On the pinned `00..1f` / `a0..c3` vector
(`82,164` permutations), `bench_sce_fast.py` verifies exact 5,646-byte parity
with `software.sig` and reduces emulated RV32 instructions from `1,256,594,661`
to `15,372,462` (`81.74x`) and combined `MSG`/`HOUT` MMIO payload transfers
from `32,865,600` bytes to `5,643,392` bytes (`5.82x`). Physical board timing
and silicon `MSG` retention across `START` remain gated on an authorized
benchmark.

## Checks

From the workspace containing `leankey`, `lean-native` and Lean 4.36.0, with
current LeanKey dependency oleans, the built lean-native executable, LLVM/Clang
and LLD 18, GNU coreutils, Python 3.12 and uv:

```bash
export PATH="$PWD/lean-4.36.0-linux_aarch64/bin:$PATH"
cd leankey/plugins/bao1x
export UV_CACHE_DIR="$PWD/build/cache"
uv venv --no-python-downloads build/venv
uv pip install --python build/venv/bin/python unicorn==2.1.4
bash offline/run.sh
bash offline/digest.sh
bash offline/host.sh
bash offline/usb.sh
bash offline/adapter.sh
bash offline/device.sh
bash offline/qemu.sh
bash offline/adapter_qemu.sh
bash offline/run.sh --signer
```

Only setup needs a wheel download on a cold cache. The last command is optional and
slow; prefer QEMU for full signatures. Outputs in `build/chain/` include host `.ll`,
RV32 `signer.o`, stack `signer.su`, `chain.map`, `chain.dis`, `chain.elf`, `chain.nm`
and the flat `chain.bin` loaded at `0x10000`. No firmware packaging or device I/O.

`digest.sh` relinks the same bitcode with digest, index and search entry points for direct
RV32 testing. It compares all 17 indices, digest and untouched arena bytes against Python
for 66 inputs, then routes each of 256 isolated bits including all masked positions.
It also tests each bit's WOTS digit weight and invokes both searches near exhaustion,
including a carry from 18 bytes of `ff` to zero. The two successful WOTS cases compare
the entire 652-byte result with Python chains. These tests inject a starting counter,
not four billion iterations. The extra entry points are not exposed by `run.sh`.

`host.sh` consumes the `.ll` emitted by `run.sh`. It uses the test-only `host.c` entry
point, which accepts seeds from stdin. Its default mode bypasses authorization and its
`--demo` mode simulates a button and last-ticket readback, not durable storage. Do not deploy it.
Two public seeds exercise repeated, all-zero, all-one and pseudorandom messages. The first
public key and signature must equal the upstream fixture. Python verifies every signature
and rejects its one-bit mutation. `--signer` runs the full fixture on emulated RV32.

`qemu.sh` requires `qemu-riscv32`. It embeds the flat image from `run.sh` unchanged at
`0x10000` in a Linux test executable and compares the embedded bytes against the original.
Only the fixture wrapper uses syscalls. It invokes `completeDemo` with simulated slot values
`(339998,339999)` and `(340000,339999)`, then compares the result to the upstream vector
and verifies it independently. This is not a storage, USB, reset or board test.

`adapter_qemu.sh` uses the objects from `run.sh` and `adapter.sh` in a separate RV32
Linux test ELF. It runs `leankey_hw_entry` with simulated input, button, journal and
output. Only the test wrapper captures the reply and reports a four-byte watermark on
stderr. It fills a 4096-byte stack with `a5`, checks the restored stack pointer and
reports the depth of the lowest changed byte. This may underestimate actual usage and
does not check the real USB call stack. Neither fixture should be packaged for a board.

## Hardware adapter without a board

`device.sh` links the arm64 compilation of the emitted Lean LLVM to the actual `hal/device.c`
and test-only I/O in `device_fixture.c`. The CLI sends the fixture over a pseudo-terminal.
The harness simulates reading both slots, observing a button release and press, committing the
last ticket and reading it back. The real client verifies the reply before emitting it.
Failure tests include stale reads, a held button and interruptions on both sides of the write.
Lean receives the result of `confirm()`; its correspondence to a fresh physical press is
trusted. Neither PC13 isolation nor the real duration of 1024 samples is established.
The one-shot adapter wipes its arena and services control events without reading another
request before returning to the reset handler. The bounded wait is not a calibrated delay.
This process does not load `usb_cdc.c` or access any physical serial port.

`usb.sh` instead runs RV32 `hal/usb_cdc.c` with a synthetic event ring, endpoint state and
MMIO in Unicorn. The TX path holds one DMA buffer until its matching successful completion.
All chunks share a polling budget. An interruption may deliver a prefix, even the entire
signature before the final acknowledgement. Errors latch until initialization, never resend.
Observed extra OUT data, a falling CDC DTR after assertion, disconnect or bus reset stop
further submissions. Each DMA submission is irreversible: cancellation cannot retract a
pending chunk. A host timeout or close without an observed event is not device cancellation.
There is no polling inside key generation or signing. The charge is never refunded.
Busy commands, commands that do not complete and endpoints that never enable now latch
failure. EP0 requires successful, ordered completions for the data (if any) and status
descriptors before another SETUP may reuse the buffer. Overlap, including a host abort
followed by a new SETUP, terminates the session rather than attempting recovery. Repeated
configuration must not reinitialize a live bulk ring. This assumes one event per requested
completion in descriptor order, including the initial address status, and no stale events
after ring wrap. Unlike Xous we do not accept setup tag mismatch as success.
Poll counts are not milliseconds. Real enumeration, button timing, cache coherency and reset
behavior require silicon tests. This is not a proof of the USB driver.

`adapter.sh` compiles the startup assembly, HAL and Lean signer into a relocatable RV32 object.
Only linker layout symbols and `storage_read_block` / `storage_commit_block` may remain
unresolved. `hal/journal.c` passes eight little-endian words to the Lean codec. The block
interface must synchronously copy all 32 bytes or report failure. The block target, not
the C stack buffer, must be 32-byte aligned. Never retain the caller's pointer.

For the public fixture only, the words are `0x4c4b1a00 + slot` (format 1, b=10),
340000, the first 16 public-key bytes in wire order, ticket, and ticket XOR `0xffffffff`.
The tag detects mix-ups; it does not authenticate storage or prove unique key binding.
`demo_roundtrip` and `decode_exact` describe the word codec. The RAM-only `record.py`
fixture checks its RV32 ABI against the upstream public key, all one-bit corruptions
of a final pair and each byte-prefix cut of one update. It is not the earlier full
QEMU signing fixture, which substitutes the journal at the ticket interface.
It also links the startup object alone at synthetic addresses to exercise `_trap_reset`
in Unicorn. With an unusable stack pointer, it checks that the 65536-byte arena is wiped
before the reset register write. This requires writable SRAM and a functioning CPU. No
stack, register, cache, pending DMA or power-loss erasure is implied. The legacy self-test
has no signing arena and is compiled separately with `LEANKEY_LEGACY_SELFTEST`.
The relocatable adapter excludes test storage. For the separate `layout.elf` check,
`adapter.sh` links that object with RAM-only records under `hw/link.ld`. Never install
this fixture. `layout.py` checks load ranges, then runs the linked startup up to the
adapter entry with dirty SRAM. It checks the live trap vector, stack pointer and BSS,
not the boot signature, USB controller, durability or measured stack usage. The payload
leaves both the initial 768-byte header and the next partition header untouched.
The second stage intercepts USB and button calls, not the journal. Blank and exhausted
records must reach the reset path with a wiped arena. The final available ticket must
reach `completeDemo` with the exact updated records after two reads and one commit.
Execution stops at that entry, before signing.
There is no default location for persistent writes.
The production backend needs two reserved, independently writable, provisioned slots bound to
this key and profile, uncached durable readback and a verified power-loss contract. Never
initialize an unreadable journal to zero. The only coherent pairs are `(0,0)` and consecutive
counts at most 340000. If only the selected older slot tears, the surviving high count fixes
both possible valid outcomes: its previous neighbor or the next ticket. Other pairs lock out
signing. This cannot detect restoring both slots, corruption of the surviving slot, or a
readback that loses durability later. No test here writes ReRAM or packages a UF2.

## Assumptions and limits

- This tests the current LLVM emission, not production LNIR lowering. Strip
  host layout and triple, normalize cross-module Lean symbol prefixes and discard
  unreachable wrappers. Pointers become 32 bits but emitted USize stays i64.
  The only supported box is scalar zero (tagged pointer 1).
- ILP32 registers `a0..a4` carry offset, length (58), buffer, start and
  exclusive stop. The caller supplies a valid region. The buffer is uniquely
  owned, represented by a raw 65536-byte arena at `0x40000`, not a Lean object.
  Reads and in-place writes check pointer identity and the full 64-bit index.
- Seven deterministic cases cover empty and reversed ranges, one step,
  a partial chain, all 15 steps, a byte carry and the unsigned upper boundary.
  The larger counters stress the ABI outside WOTS parameters. Check the returned
  pointer and every byte including the final big-endian counter and 18-byte
  result, except scratch `[0,400)` for active chains. Four negative calls
  require traps for an out-of-range read, a high index word, a foreign buffer
  and unsupported boxing.
- The symbol gate rejects unresolved, heap and Lean allocation/application
  symbols. Static frames must be at most 512 bytes. Each run has a separate
  4096-byte stack ending at `0x30000` and a ten-second return deadline (1800 seconds
  per full keygen or sign). A touched-byte watermark can underestimate stack use.
  These checks do not prove a global stack bound, compiler correctness,
  full signature compatibility or silicon behavior.
- For a raw `signF`, `replySize` must be sampled before `sealReply`. The latter destroys the flag, seed,
  cache and scratch. It leaves only bytes `[23000,28646)` when the original flag was zero,
  and zeros everything on failure. This does not establish that the call was authorized or
  that fresh signature bytes were produced. Never use a cleared flag as proof of success.
  The one-shot `finishDemo` handles this internally and preserves a failure marker on
  refusal. Read `replySize` on its result. Only the platform can ensure a fresh commit,
  stable message, one invocation per ticket and physical confirmation.
- `completeDemo` also checks the exact pair of journal slots before accepting a readback.
  `__wrap_memset` implements LLVM's generated arena fills and traps outside the arena.
