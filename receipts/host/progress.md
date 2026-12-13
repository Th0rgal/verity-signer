# DGX checkpoint, 2026-12-12

## Direct upstream Lean imports

Use the full `ethereum/lean-sphincs` checkout as sibling `../lean-sphincs`
at `a6d1db60a25539857124079b45ddc0c08d9fca65`, not the source snapshot.
Lean 4.36.0, upstream manifest VCVio `f1e63c780de398fb62206dd5890f27e1ad64e0e6`,
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
(cd ../lean-sphincs/formal && lake exe cache get)
bash scripts/check_upstream.sh
```

The upstream `Scheme.Spec` build completed. The separate bridge builds into
a fresh directory, without adding Mathlib to firmware. All accepted roots
use at most `propext, Quot.sound`. The SHAKE proof uses a constructive
indexed vector lemma to avoid a `Classical.choice` dependency. The oracle
witness shows the forward assumption is inhabited, not that any inverse is
correct. The results quantify over all other deterministic oracle answers.
The exhaustion mutant is returning any successful counter with zero tries.

`UpstreamTrace` extends the audit to 42 printed roots. The reference computes
disclosures from the packet, provisioning, authorization and upstream scheme,
not from the implementation result. A skipped invocation, a completed refusal
or failure, and a signature are distinct observations. For any two visit lists
with the same disclosures, all returned 65,536-byte snapshots agree, even
when other arena data differ. `cut_then_refusal` checks ordering and
`residue_mutant` excludes a nonzero seed byte at offset 400. These are final
Lean values, not physical RAM, bus events, time or transport observations.
The audit ran with fresh bridge artifacts and no forbidden dependencies.

`keyed_sign_upstream` now connects the fixed-buffer signer to upstream keygen
and signing, including `none`. `public_key_upstream` covers the 36 public
bytes. `chunks_eq` covers every positive width, including partial tails;
`reject_zero_width` checks the known difference at zero. `entire_arena`
relates every byte after `completeDemo` to the public gate and upstream result.
On refusal or search failure only byte 646 is nonzero (value 1). On success
only the signature interval `[23000,28646)` may be nonzero. The final-ticket,
stale-readback and exhaustion checks use actual slot pairs. These are Lean
value semantics, not an erase guarantee for RAM, registers or compiler spills.

The upstream `verifyLayer`, FORS and WOTS reconstruction bridges passed.
A separate comparison of the full verifier typechecked but was excluded from
acceptance: `#print axioms leanSphincs.Spec.verify` itself printed `propext,
Classical.choice, Quot.sound` via the UInt8 order instance used for `==`.
No allowlist change. `release_upstream` instead proves the exact upstream
signature verifies with `LeanKey.verify`, which uses decidable byte equality.
No inference to native code execution or physical confirmation is made.

## Linked selector and acknowledgement, offline only

Use sibling checkouts, Lean 4.36.0, LLVM 18 and the offline adapter prerequisites.
The emitter baseline is lean-native `b393177b82659de01014e83f2f5b37c35ff841f2`.
For validation use its proof-only extension `1a85a3679abdd3b3b7418a30384e9e2e6cf2ffda`
([PR 240](https://github.com/Th0rgal/lean-native/pull/240), stacked on
[PR 239](https://github.com/Th0rgal/lean-native/pull/239),
[PR 238](https://github.com/Th0rgal/lean-native/pull/238),
[PR 237](https://github.com/Th0rgal/lean-native/pull/237),
[PR 236](https://github.com/Th0rgal/lean-native/pull/236),
[PR 235](https://github.com/Th0rgal/lean-native/pull/235),
[PR 234](https://github.com/Th0rgal/lean-native/pull/234),
[PR 233](https://github.com/Th0rgal/lean-native/pull/233),
[PR 232](https://github.com/Th0rgal/lean-native/pull/232) and
[PR 231](https://github.com/Th0rgal/lean-native/pull/231)).
Turbo baseline `c37b8c79c55054006e176c42d434d62c739fd94c`; refresh to
`5e011cb94f8d051714e749b9a64e27e961015297` changed benchmarks only.
Further refresh `4d75175092df902b35288e98195058c221a2c3a3` changed documentation only.
Refresh `431fc10bffac406a4d2ca1be303d549b9bc277a5` changed research gates,
benchmark scripts, tests and documentation, not the compiler binary sources.
Refresh `c1fe38dc82383c644da1af001b3819d4921bf844` adjusts only the dependency
tampering test in `module_builder.rs` (auditor bootstrap and byte rewrite).
Upstream scheme head observed: `a6d1db60a25539857124079b45ddc0c08d9fca65`.

```sh
bash plugins/bao1x/offline/adapter.sh
python3 scripts/validate_rv32_target.py --mutants
python3 scripts/test_rv32_target.py
python3 scripts/validate_rv32_ack.py
bash scripts/check_upstream.sh --rv32
```

`Frame.refusal` and `Frame.handoff` start at `0x60074158`. The linked
226-byte `completeDemo` body includes the 8-byte prologue, two copies of
the 8-byte stack restore sequence and an unused 2-byte trap. Stack words
are checked for alignment and permission on each byte, little-endian. The
12 saved bytes at incoming sp minus 12 through sp minus 1 must be above the
arena. `stack_witness` uses the fixture's `_stack_top` value `0x611ffff0`
as an example, not a proof of the caller's runtime sp. `overlapping_stack`
refutes separation with a frame starting at the arena base.

Incoherent counters return to `ra & 0xfffffffe` after the wipe. Coherent
counters tail-call the RX symbol `l_LeanKey_Fast_finishDemo` at `0x60073a9c`
with the arena unchanged and the expected five arguments. The proof checks
the tail jump, not the 1,468 bytes of the destination body. Both paths restore
ra, sp and all callee-saved integer registers and preserve gp and tp. Neither
path wipes the three stack words. No register or stack secrecy claim follows.

`checked_dispatch` starts after the prologue at `0x60074160` (file
offset `0x13fa0`). For all pairs of counter words, 4, 5, 7, 9 or 11 steps
choose the refusal PC `0x60074188` or the acknowledgement PC `0x600741e6`
according to the source coherence predicate. On acceptance another 18 steps
reach `0x60074228` with the original buffer pointer and arguments satisfying
the upstream output rule under a Lean `finishDemo` continuation.

`checked_refusal` continues the invalid-counter path through the 84 bytes
at file offset `0x13fc8`, PC `[0x60074188,0x600741dc)`. It executes the
linked `lean_native_rt_box` at `0x60062444` (file `0x2284`) rather than
assuming a runtime contract. After the gate, the prefix takes 15 steps, the
loop takes 65,535 times 11 and the flag write sequence takes 12, for 720,912
modeled instructions. This is not a cycle count or a silicon measurement.
Starting with arbitrary data and a0 pointing at `0x61000000` at gate entry,
the final arena contains one at offset 646 and zero everywhere else. Every
data byte outside the arena is unchanged. The final a0 points at the arena.
The model checks stores against a permission map permitting at least that
arena. It assumes ordinary RAM separate from immutable code. It does not
model power loss, DMA, interrupt handlers, physical remanence or stack restore.

`Admission.checked` starts at the same `completeDemo` entry on coherent slots.
The next 38 bytes at `0x60073a9c` save five words in a 32-byte frame and
test length, button and recovered count. The model reaches `0x60073ac2` only
for length 36, button 1 and count below 340000, otherwise `0x60073f26`.
The latter leads to the scalar refusal path checked by `Reject.returned`.
The gate preserves the arena, high counter and acknowledgement. Incoming sp
minus 20 through sp minus 1 must be accessible and above the arena. The
compiler proof extension supports permission-checked LBU and C.ADDI16SP.
Compiler checks: 479 build jobs, 952 pure roots and 16 LRAT roots, lint
clean, turbo-lean audit-spec and both hosted Tier-0 checks passed.

`Message.checked` extends that same execution to the exact decision made
by the first 1064 bytes of `finishDemo`. On the scalar pass path, the
model executes the runtime helper for each inspected byte, checks the arena
pointer, and compares offsets 500 through 535 against 160 through 195 in
order. A mismatch exits at `0x60073f40`. Only a complete match reaches the
increment and comparison at `0x60073ebe`. A stale or missing acknowledgement
exits at `0x60073fa2`. The branch to `0x60073ec4` is equivalent to the
independent `Authorized` predicate. All four exits preserve the input arena.
The proof assumes coherent initial slots, an accessible separated stack,
the specified arena pointer and permissions. It does not authenticate the
button or readback, implement durable writes or prove the code after the exits.
Kernel counterexamples cover ignoring the last byte and omitting the increment.

`Machine.decision` removes the coherent-slot precondition. `Reject.returned`
checks all policy denials from `completeDemo` entry through the masked return
address, with the caller ABI restored and a0 pointing at the arena. The
scalar and message exits share the clear region at `0x60073f4c`; the ticket
exit uses `0x60073fae` then jumps back to `0x60073f76`. Each region clears
65,536 bytes in 720,891 modeled instructions before the common flag store.
Every refusal returns one at offset 646 and zero in the rest of the arena.
The exact data map retains 12 bytes of stack saves for incoherent slots or
20 for coherent slots. This is not a trace or stack confidentiality claim.
Authorized calls execute the 18-byte call setup and reach the mapped
`l_LeanKey_Fast_keygenF` entry `0x60070830` with the arena unchanged,
a0 and s0 at its base and ra `0x60073ed6`. The RAM-only fixture is not
installable signer evidence.

The full bridge audit passed 122 roots with at most `propext` and `Quot.sound`.
`simultaneous` constructs one fetch map from the linked function and runtime
bytes and proves `Message.Layout`, `Reject.Layout` and the keygen call bytes.
The checker rejected 76 changes: ten refusal and epilogue mutations, two
keygen argument/target mutations, eight message and ticket mutations,
one at each of the 38 prologue and scalar positions plus 18 earlier changes
including frame offsets 3, 132, 212 and 222, gate offsets 0, 20 and 39,
refusal offsets 10 and 50 and inversion of the runtime trap branch. These
are byte identity checks, not proofs about arbitrary mutants.

### Keygen prefix and crypto return sites

`bash scripts/check_upstream.sh --rv32` passed 138 printed roots with only
`propext` and `Quot.sound` allowed. `python3 scripts/validate_rv32_ack.py`
checked one fetch witness and rejected 90 mutations. Five ELF mapping tests
passed with `python3 scripts/test_rv32_target.py`. Upstream main heads were
unchanged on refresh: lean-sphincs `a6d1db60a25539857124079b45ddc0c08d9fca65`,
lean-native `b393177b82659de01014e83f2f5b37c35ff841f2` and turbo-lean
`c1fe38dc82383c644da1af001b3819d4921bf844`. The checked model is lean-native
`1efd8d1b499a6879f704b82f36417a79880daf33`.

`address_entry` extends `decision` by 27 instructions on approval, through
the first 66 of 12,762 keygen bytes. Four saved words require the next
16 stack bytes below the 32-byte `finishDemo` frame. The pointer check
passes, byte 646 is cleared, and control reaches `address` at `0x60065a6c`
with link `0x60070872`. `Frame.store_byte` relates an arbitrary in-bounds
RV32 byte update to Lean `store` over all arena positions.

Separately, `CryptoReturn.resume` starts at `0x60073ed6` or `0x60073fec`.
It requires the represented output and `Ready`, not a claim that either
callee returns correctly. A nonzero byte 646 takes 720,932 modeled steps
to return the refusal arena and restore the caller ABI. Zero takes 17 steps
to `signF` (`0x6006a83a`) or 22 to `sealReply` (`0x60065fbc`). No cycles,
hardware execution, stack erasure or full signing refinement are inferred.

### Linked arena release

The model at `1b092016d28d72c6febe698f3f92ea3cff4bc91b` adds RV32I `SRLI`
with a five-bit shift amount. Arithmetic shift and reserved encodings are
rejected. `lake build LeanNativeProofs LeanNative.Semantics.RV32Memory`
passed (479 jobs, 956 pure roots and 16 existing LRAT roots). Lint and
turbo-lean audit-spec passed (3,416 audited). Both hosted Tier-0 checks
passed for this exact head in lean-native run `49028258948`.

The same RAM fixture maps `sealReply` to 214 bytes at `0x60065fbc`.
`Seal.refines` starts with an arbitrary represented buffer and proves
the exact data map, six stack saves, restored ABI and all final arena bytes
through the masked return. The prefix clears offsets 0 through 22,999.
The suffix starts at 28,646 when the original flag was zero and 23,000
otherwise. The induction proves that the upper-bound failure edge is never
taken. `boundary_mutant` distinguishes a suffix that starts one byte late.

`Machine.release` starts at the `signF` return PC, not at signer entry.
With `CryptoReturn.Ready`, a represented buffer, accessible separated frame
and ordinary permitted arena RAM, success takes 769,519 modeled instructions
and failure takes 720,932. These counts exclude the signer, interrupt and
peripheral behavior. The result is a buffer-confinement theorem, not a
signature-validity or constant-time claim. No new board operations.

`bash scripts/check_upstream.sh --rv32` passed 155 printed roots, all
within the allowlist. `python3 scripts/validate_rv32_ack.py` checked the
combined fetch witness and rejected 98 mutations including eight additional
changes to stack allocation, flag load, prefix loop, flag branch, suffix
store, logical shift, saved link and trap encoding.

### Address specialization

The 76 bytes at `0x60065d26` in `l_LeanKey_Fast_address` execute 34
modeled instructions including three runtime calls. The store at
`0x60065d46` writes `zero` to offset 723, not the top byte of an unrestricted
32-bit tree. `TreeStore.run` gives the exact stores for all register values
with the arena base in `s0`. `TreeDomain.refines` connects those stores to
`put32 (put32 input 719 0) 723 tree` when `s4` holds a tree below `2^24`.
`source_trees` uses the 28-bit bound on `indexF`, without assuming successful
search. Zero and both shifted indices fit. `out_of_domain` refutes the
unrestricted claim at `0x01000000` for every initial memory and arena.
At this checkpoint the call-site register transfers and the rest of `address` were open.
`bash scripts/check_upstream.sh --rv32` passed 160 printed roots within the
allowlist. `python3 scripts/validate_rv32_ack.py` checked the shared fetch
witness and rejected 101 mutations, including changes to the first shift,
the high-byte store and the low-byte store. All three upstream main pins
were unchanged on refresh.

### First linked address return

`Address.refines` covers the 1,042-byte local function at `0x60065a6c`
under its pointer, tree, permission and stack hypotheses. The normal path
executes 564 modeled instructions: 10 for entry, 18 for setup, 324 for
the 18 public-seed byte copies, 201 for the fields and 11 for return.
`Address.first_call` extends any dispatcher run ending in `AddressEntry`.
The actual zero tree argument satisfies the specialization. The return PC
is `0x60070872`, with `s0` and `s1` pointing to the arena representing
`address (store input 646 0) 0 0 9 0 0 0`. Above the arena the memory equals
the frame save, not a wipe. No return pointer in `a0` is assumed or proved.
`Address.stack_witness` checks the additional frame at the sample stack top.
This is the RAM layout fixture, not a booted image or a timing measurement.

`bash scripts/check_upstream.sh --rv32` passed 178 printed roots with only
`propext` and `Quot.sound` allowed. `python3 scripts/validate_rv32_ack.py`
checked the simultaneous fetch witness and rejected 117 mutations, 19 in
`address`. `python3 scripts/test_rv32_target.py` passed five mapping tests.

### First linked sponge call

`KeygenSponge.enter` extends the dispatcher run reaching `AddressEntry` by
1,321 modeled instructions (564 for address, 181 for the domain, 568 for
the seed and 8 for the call). The common copy proof accounts for the missing
trailing runtime call on byte 31. At `0x60064dd6`, the represented arena is
`prepared input`, and `a0` through `a5` carry 31, 700, 72, 432, 50 and the
arena base. `KeygenSponge.source` exposes this invocation in `keygenF`.
The link is `0x60070dd8`. The sponge result is not yet a machine theorem.

The same RAM fixture passed `bash scripts/check_upstream.sh --rv32` (188
printed roots within the allowlist) and `python3 scripts/validate_rv32_ack.py`
(129 rejected mutations). The keygen prefix now covers 1,448 bytes, including
all 32 source loads and destination stores. The ELF mapping check identifies
the local `sponge` symbol; it does not certify the body at that symbol.

### First absorption block

`SpongeClear.refines` executes 2,438 modeled instructions from `0x60064dd6`
to `0x6006577a`: 14 frame instructions, 17 argument and pointer checks,
199 eight-instruction runtime calls, five instructions to enter the wrapper,
and 810 in `__wrap_memset`. `ZeroLanes.represents` relates the exact 200
byte writes to `zeroF`, including unchanged bytes from offset 200 onward.
The 199-byte and 201-byte mutants disagree at the two boundary offsets.
`ShortAbsorb.enter` executes 12 more instructions. The input length 72 is
below the rate 136. The linked call enters `xorLanes` at `0x600640ee` with
registers `a0` through `a6` equal to 700, 72, 31, 1, 0, the arena pointer
and 0. No claim is made for the skipped full-block path.

`FirstBlock.dispatch` joins these results to the refusal and acceptance
paths from `completeDemo`. `FirstBlock.stack_witness` discharges every
prefix stack hypothesis for the sample permissions and incoming stack top,
independently of all other register values. In `--rv32` mode the fresh build
also imports the generated byte witness into the proof context, checks
`linkedFirstBlock : FirstBlock.Code witness` and specializes the total
two-outcome theorem as `linkedDispatch`. This does not certify the loader,
compiler in general, actual board stack, physical memory or later instructions.

`bash scripts/check_upstream.sh --rv32` passed 207 module roots and three
generated roots (`simultaneous`, `linkedFirstBlock`, `linkedDispatch`), all
within the allowlist. `python3 scripts/validate_rv32_ack.py` rejected 153
mutations, including the block-length test, final-block selector and call
destination. Five ELF mapping tests passed. The three upstream main heads
remained unchanged on refresh. The next unproved callee is `xorLanes`,
whose linked body uses C.SLLI, C.SRLI, SLLI, ANDI and SLTIU not yet modeled.

### First lane address and byte

The proof extension at `8a91b5d081855254412d16153e0941545827ce8c` models
those five instructions. `lake build LeanNativeProofs LeanNative.Semantics.RV32Memory`
passed 479 jobs (961 pure roots and 16 existing LRAT roots). Local lint and
turbo-lean audit-spec passed (3,421 audited); both hosted Tier-0 checks passed
on that SHA in run `49033486542`. The refreshed turbo-lean main at
`c1fe38dc82383c644da1af001b3819d4921bf844` did not change the release
binary's relevant build logic. The local binary remains the baseline above.

The unchanged offline `layout.elf` has SHA256
`32c56c704bd4bc2dff26d2b907eac83477302af864c4b821295cf49c305f0f5b`.
`FirstLane.dispatch` extends the accepted path by 40 modeled instructions:
14 frame instructions, 21 for setup including the runtime call, two for
the lane address and three to spill the address, read the byte and spill
its zero-extended value. `XorIndex.arithmetic` checks lane offsets for all
indices 0 through 16. The first call uses lane zero. Its stack stores do
not alias the represented arena. `FirstLane.stack_witness` exhibits space
for this prefix with initial sp `0x611ffff0` in the sample permission map.
It does not establish a physical stack bound. The refusal path is unchanged.

`LaneLoad.Layout` checks the eight linked triples, including the last one
using `s1` rather than `a0` as its address. No execution of the intervening
instructions or of the remaining seven loads follows from layout alone.
The continuous proof stops before ANDI at `0x60064146`. No board operation
was performed for this check.

`bash scripts/check_upstream.sh --rv32` passed 220 module roots and four
generated roots within the allowlist. `linkedDispatch` now equates the
zero-extended `a0` with `Fast.byte` for the first byte of the cleared state.
`LaneLoad.source` relates represented memory to the shifted source byte for
all 17 active lanes and all eight positions. `python3 scripts/validate_rv32_ack.py`
rejected 172 mutations, 19 in `xorLanes`. Five ELF mapping tests passed.
See the [Sail checks](../sail/README.md) for the separate action comparisons.

### Complete eight-byte state read

`LaneSweep.walk` composes the repeated instruction blocks from a list of
registers and spill offsets. Each step checks the ADDI, the linked runtime
call, an optional offset spill, the address addition and the three-instruction
pointer spill, byte load and value spill. The last address uses C.ADD into
`s1` rather than ADD into `a0`. The 95 steps from `0x60064146` include ANDI,
four 13-step blocks and three 14-step blocks. They preserve all bytes below
the stack separation boundary. The earlier index and first load add five
steps. These are modeled instructions, not cycle measurements.

`linkedStateRead` specializes `StateRead.refines` to the same ELF fetch map
and a concrete sample permission map and sp `1629486784`. For any represented
arena and any lane 0 through 16, the eight words at stack offsets 60, 56,
44, 40, 36, 32, 28 and 24 reconstruct the source `Fast.ld` in little-endian
order. It does not assume any initial spill contents. A one-bit example
distinguishes swapping the first two slots. This is a mathematical reading
of the spills, not an instruction claiming to assemble a 64-bit register.

`linkedDispatch` reaches the same end PC `0x60064212` from `completeDemo`
on the authorized path. The earlier clear makes this lane zero. The separate
arbitrary-data theorem prevents that special case from hiding an endian or
offset mistake. `StateRead.live` recovers the next block's registers from the
execution, including source offset 700, length 72 and the final-block bit.
No input bytes, padding or XOR after this point are certified yet.

On the unchanged `32c56c70` RAM fixture, `bash scripts/check_upstream.sh --rv32`
passed with 237 module roots and six generated roots using only the allowed
axioms. The layout check uses an explicit optional spill test rather than a
library membership decision that pulled in `Classical.choice`. Reducing the
seven PCs before kernel evaluation avoids the excessive memory use observed
with the unsimplified certificate. `python3 scripts/validate_rv32_ack.py`
rejected 184 mutations, including 12 new changes to the mask, offset, call,
spill and address instructions. `python3 scripts/test_rv32_target.py` passed
all five mapping tests. No board operation or storage write was attempted.

### First input byte, including zero fill

On the same `32c56c70` fixture, `linkedDispatch` now continues the authorized
path for 22 more instructions, to `0x6006424a`. Register `s8` holds exactly
`Fast.inB` for the first byte of the keygen hash region, not the first byte
of a user message. The four stack stores preserve the state words and the
represented arena. Rejection still returns the exact refusal arena.

`linkedInputRead` starts at `0x60064138` with the sample permissions and
stack, any represented input and any active lane. Given the final-block
flag and region fields, it recovers `Fast.ld` and the lane's first raw
`Fast.rdz` byte. The in-range path takes 122 modeled instructions. The
other path takes 108 and ends at `0x6006436a` with zero, without reading
outside the region. The index sum uses `UInt32` as in `rdz`. These are
not silicon timings. `domain_boundary` refutes treating raw zero as the
final domain byte at offset 72 for every input. Neither padding nor the
remaining seven input bytes are proved here.

`bash scripts/check_upstream.sh --rv32` passed with 250 module and seven
generated roots within `{propext, Quot.sound}`. The ELF validator rejected
all 19 new opcode mutations, including the zero-fill instruction. The five
mapping tests passed. No hardware access. Upstream heads were unchanged:
`a6d1db60a25539857124079b45ddc0c08d9fca65` (scheme),
`b393177b82659de01014e83f2f5b37c35ff841f2` (compiler main),
`c1fe38dc82383c644da1af001b3819d4921bf844` (turbo-lean main). The proof
uses the compiler branch at `8a91b5d081855254412d16153e0941545827ce8c`.

### Second input byte and shared region loads

`RegionRead.run` replaces the single-site `InputLoad.run`. The same 15-step
proof covers five linked sites, including the third byte where the load
overwrites its address register. `RegionValue.read` proves the index plus
region offset does not wrap, permission follows from the arena bounds and
the byte equals `Fast.rdz` when the index is in range. The earlier addition
of a block base to a lane position still uses the source `UInt32` semantics.

`linkedInputRead` now follows both entry edges for the second byte. From
`0x60064138`, the first part takes 122 or 108 steps. The second adds 17
steps when in range or three otherwise. The result retains both raw bytes
in `s8` and `s3`, the exact state word and the represented arena. In a
one-byte region containing 17 with 99 immediately after it, copying the
first byte or reading past the end both disagree with the required zero.
`linkedDispatch` reaches `0x60064396` on authorization with both source
`inB` values. Six other input bytes and actual padding remain open.

The preceding checkpoint's full validator run rejected 203 mutations.
On the unchanged fixture the extended validator rejected nine more targeted
mutations, covering four further load sites, both pairs of gate instructions
and the second zero fill. `bash scripts/check_upstream.sh --rv32` passed
with 257 module roots and seven linked roots using only `propext` and
`Quot.sound`. All five ELF mapping tests passed. No silicon claim.

### Five keygen input bytes

`FiveBytes.dispatch` specializes to the same `32c56c70` fixture through
`linkedDispatch`. From `0x60064396`, the accepted run takes 19 modeled
instructions for the third byte, then 17 and 18 for the next two. At
`0x600642ba`, `s8`, `s3`, the word at `sp + 12`, `s0` and `s4` hold the
zero-extended `Fast.inB` values for positions zero through four. The proved
postcondition includes the represented arena, original state-lane words,
and exact register and memory transitions. The refusal result is unchanged.

`ThirdRead.refines` checks both entry PCs, including the zero store from
`x0`. `MoreReads.refines` covers both successive load-or-zero decisions.
`InputOffsets.fifth_read` recovers the offset words 5, 6, 7 at stack slots
108, 104, 112 and the region base index and length at 116 and 120 from the
actual prior stores. These are not new initial memory assumptions. Only the
first two bytes have a composed arbitrary-lane proof from the index step.
Positions five through seven, padding, lane XOR and subsequent crypto remain
open on this machine path.

With Lean 4.36.0, `bash scripts/check_upstream.sh --rv32` rebuilt 278 module
roots and seven generated roots within `{propext, Quot.sound}`. The final
run started after the module list was fixed; an earlier run interrupted by
an edit to the running script was discarded. `python3 scripts/validate_rv32_ack.py`
rejected all 232 changes, including 20 new mutations to the third, fourth
and fifth input gates, stores and zero paths. The five mapping tests passed.
No device operation was attempted.

### Sixth keygen byte and stack reload

The authorized branch now reaches `0x6006440c` in the same RAM fixture.
`SixthRead.refines` executes 22 more instructions from `0x600642ba` when
the index is in range. The two words reloaded from offsets 108 and 116 are
5 and 0 on this path. The earlier proofs supply these values; the caller
does not choose them. The program saves the region offset at `sp + 20`,
computes the address, then reuses `s5` for byte zero. Byte one is recovered
from `sp + 8`, byte two from `sp + 12`, and bytes three through five are
in `s0`, `s4`, `s1`. `SixthRead.dispatch` also retains the original arena,
state words, region length and offsets for the last two reads. This is not
a proof of the remaining absorption, non-final blocks or the permutation.

`bash scripts/check_upstream.sh --rv32` passed 285 module roots and seven
generated roots under the two-axiom allowlist. The validator rejected the
18 new single-instruction changes at the gate, load and stack restore and
all 250 mutations in the complete run. All
five ELF mapping tests passed. No device operation was attempted.

### First lane operands and first padding mask

`EightBytes.advance` extends the authorized path by 58 modeled instructions
from `0x6006440c` to `0x60064494`. Both gates take their in-range branches.
The saved word at `sp + 20` is 700 and the two positions are 6 and 7.
The loads at `0x6006443e` and `0x60064482` therefore read arena bytes 706
and 707. The write at `sp + 4` preserves byte four before `s4` is reused.
`EightBytes.operands` recovers the first state and input words without
assuming any arena contents beyond the existing representation hypothesis.

`PadValue.advance` checks eight more instructions through `0x600644ac`.
`PaddingIndex.live` derives index zero and length 72. At this position the
loaded tag is masked out. `PadValue.refines` covers other first-byte positions
given the corresponding index, raw byte, length and tag. `Padding.coincident`
rejects dropping the final bit when both markers apply at position 135.
This does not prove subsequent packing, XOR, the loop or physical execution.

`bash scripts/check_upstream.sh --rv32` passed 312 audited roots including
seven generated roots at the original pin. `python3 scripts/test_rv32_target.py`
passed five mapping tests. `python3 scripts/validate_rv32_ack.py` rejected
300 mutations through the eight-byte checkpoint, including 50 new instruction
sites. A separate targeted invocation of `bind_frame` rejected all eight
additional padding instruction mutations at `0x60064494` through `0x600644a8`.
The script now includes these sites. The ELF hash and compiler pin are unchanged.

### First lane XOR in registers

At the same ELF hash, `RV32Block.validate` connects immutable fetch to a
straight-line assignment list. For permitted stack reloads the theorem
produces the exact end PC, register fold and unchanged data. No stack pointer
writes, calls, stores or branches are admitted by the block language.
`PackBlock` and `LaneXor` instantiate it for 61 and 24 instructions with a
separately decoded jump between them. `PadOffsets.live` recovers the byte
indices from execution. `PackWords.join` and `LaneXor.pair_xor` establish
the 32-to-64-bit arithmetic bridge. `XorValue.advance` ends at `0x600646ba`
before the first write. The claim is for the first keygen lane, not the loop.

`bash scripts/check_upstream.sh --rv32` passed 325 audited roots including
the compiler block validator and the linked dispatcher. A draft of the
validator pulled in `Classical.choice` through register inequality; the
pinned head uses decidable propositions and passed the stricter audit.
`lake build LeanNativeProofs` checked 964 pure roots and 16 existing LRAT
roots. Compiler lint and `turbo-lean audit-spec` passed. These were local
checks, not a hosted full CI result or a silicon test.
The validator rejected a changed instruction byte at each of the 61 packing
sites. A separate targeted `bind_frame` run rejected all 25 mutations of the
jump and the XOR block. Both sets are now part of the full mutation script.

### Lane zero written, remaining work expressed as a Lean continuation

`WriteLane.run` covers eight calls to the boxed-value helper, eight stack
reloads, eight stores and six shifts, including the compressed shift by 24.
`LanePointers.live` derives each pointer from the earlier spills. `WriteStep.one`
shows that the write cannot corrupt the remaining pointers. `StoreValue.refines`
connects both 32-bit halves to `Fast.st` at lane zero. The low and high halves
are arbitrary in the byte-splitting proof. The first-lane dispatcher replay
reached `0x60064760` and passed 341 audited roots with `LaneResume.signing`.

`LoopEntry.advance` takes 14 more steps to `0x60064942`. The setup reuses
`sp + 44` for the arena base after consuming that state byte. Stack words
at 48, 52, 76 and 120 retain tag 31, flag 1, offset 0 and length 72.
The signed relative counter starts at `0xfffffff0`. `LaneResume.recover`
proves that reconstructing the arena from modeled memory loses no bytes.
The mathematical continuation begins at lane 1. It is not executed by the
fixture proof and is not part of the firmware.

`bash scripts/check_upstream.sh --rv32` checked 348 roots through loop entry
on the original pin. Six separately checked `RV32LoopMask` roots are now
included for the next replay. These algebraic lemmas relate wrapping offset
arithmetic to the domain and terminal bytes, not yet to loop instructions.
All reported roots stayed within `propext` and `Quot.sound`.

The full validator through packing rejected 369 mutations. Targeted runs of
the same certificate checker rejected the next 25 jump/XOR, 54 write/shift
and 14 loop gate/setup mutations. These sets are included in the script.
No device operation was attempted. The fetched main revisions of the three
upstreams still match `a6d1db6`, `b393177` and `c1fe38d` respectively for
lean-sphincs, lean-native and turbo-lean. PR 232 had a passing triage check
only, not a hosted proof audit. No reviewer approval is inferred.

### Loop reads and region boundary, 2026-12-13

The original-pin replay `bash scripts/check_upstream.sh --rv32` passed 372
printed roots through `LoopRead`, then 384 including `linkedOutside` and
the `LoopXor` code certificate at validator pin `cc402da`. This checks the
same offline fixture, not the board. The linked dispatcher now reaches
`0x600649e8` after 88 additional instructions on its authorized branch.
The eight state-byte addresses reduce to `base + 8 * lane + offset`.
`LoopReadSlots` and `LoopReadRegs` describe the exact operand locations.
The five spills and other stack writes leave the reconstructed arena equal
to the snapshot at loop entry. The refusal branch is unchanged.

For lanes 9 through 16 with this loop invariant, the 32 instructions of
`LoopZero` reach `0x6006479c` with all eight raw input values equal to
`Fast.rdz`. This is not zero padding: the later domain and terminal XORs
are still required. The 22-instruction XOR block at `0x6006485c` is checked
separately. `LoopXorValue.computed` and `access` passed separate Lean checks
with the same allowlist. No reachability from the padding code is claimed.

The previous full `python3 scripts/validate_rv32_ack.py` at `6e2a411`
rejected 462 mutations. Targeted runs of the same checker rejected all 56
loop-read and 54 zero-fill/XOR instruction mutations. The five ELF mapping
tests passed. The compiler PR adds independent source registers to shift
validation. `lake build LeanNativeProofs` passed 483 jobs, 965 pure and 16
existing LRAT roots. Lint passed and turbo-lean audit-spec reported 3,425
tight with 451 warnings. The three upstream main pins remained unchanged.

### First absorbed block and return, 2026-12-13

At proof pin `cc402dabab7ce32561a536d105d023ca2d374a4b`, a fresh
`bash scripts/check_upstream.sh --rv32` passed 423 printed roots, including
`linkedDispatch`, with only `propext` and `Quot.sound` allowed. The fixture
SHA-256 remains `32c56c704bd4bc2dff26d2b907eac83477302af864c4b821295cf49c305f0f5b`.
It is a RAM-storage layout fixture, not an installable wallet image.

`Loop.refines` discharges the remaining lane iterations by induction. The
in-range path reads eight bytes, the late path starts with eight zeros.
Both apply the domain and terminal masks, pack, XOR, store, and test the
counter. At lane 1, the cost is `8 * 428 + 8 * 299 = 5816` modeled steps.
`Absorbed.advance` adds 14 setup and 17 return steps. `LaneLink.saved`
derives the saved link from the actual call. `LoopFrame.Kept` protects
the saved words at offsets 124 through 172 throughout the loop. The
authorized path now returns at `0x600657e0`, with the entire arena equal
to the source absorption. Rejection still returns the exact refusal arena.
The software continuation starts at `permute`; it is not native execution.

Targeted certificate runs rejected 129 changed instructions in the three
in-range blocks, 79 in packing and loop control, and 63 in the stores and
epilogue. These counts describe separate runs, not a single combined replay.
They are not proof of ISA fidelity, silicon performance or physical erasure.
No device operations or persistent writes were performed.

### First permutation frame, offline only

At validator `fbe84807e62d43e44ca6daa378b14381a2dc1ac2`,
`bash scripts/check_upstream.sh --rv32` passed with
430 printed roots. The linked call sets the return address to `0x600657ea`.
`RoundsEntry.advance` takes the round-zero branch to `0x6006248e` and
preserves the complete absorbed arena and source continuation. The 432-byte
frame's top 13 words coincide with the previous 176-byte frame's saves;
this does not grant access to the rest of the larger frame. A separate
replay rejected a changed byte at each of the 16 executed frame instructions.
This checks neither a Keccak round nor a physical boot.

### Round-zero pointer guard and lane zero, offline only

At validator `486c851`, the fresh `check_upstream.sh --rv32` replay passed
442 printed roots. The compiler directory was redirected to an isolated
checkout with the identical diff while the previous mutation run used its
original oleans. The 432-byte frame assumption has a kernel witness for
`Frame.sampleRam` at caller SP `0x611ffff0`. At `0x600625ac`, 41 steps
after frame setup, x18 holds the first absorbed byte. The next 77 steps
reach `0x60062642` with the exact source lane split between stack offsets
368 and 364. The arena and the keygen continuation remain unchanged.
Two targeted runs rejected 37 and 49 changed instruction encodings. Five
ELF mapping tests passed. The generated Sail comparison checked all 512
C.ANDI operand combinations, not the complete decoder or processor.

### Round-zero column four, offline only

With the same isolated `486c851` sources the fresh `--rv32` replay passed
453 printed roots. The byte-bound proof reaches `0x60062976` after another
430 modeled instructions. Ten ordered spills reconstruct the five `Fast.ld`
values at indices 4, 9, 14, 19 and 24. This is not yet a column parity proof.
Separately, the combined mutation run launched against `fbe8480` before the
frame extension finished with 846 rejections, including all three instructions
of the call to `roundsF`. It did not cover the callee. The new column test
is a separate run.

### First theta scratch write, offline only

At `253149e`, `bash scripts/check_upstream.sh --rv32` compiled the bridge
in a fresh directory, checked 486 printed roots and bound `linkedDispatch`
to the same RAM fixture. After `0x60062976` the next 270 steps spill 27
bytes, 125 steps finish the operand reads and runtime call, 103 steps form
the rotated parity of column one, and 103 steps combine both columns and
write lane 25. At `0x60062e5a` the whole arena matches the first `trp`
update. `ThetaWrite.source` proves that resuming at lane one on that arena
preserves the keygen result. The generic store proof now covers all 50
lanes including scratch, not just the 17 rate lanes.

Separate targeted tests rejected 270 column word mutations, 235 byte
spill, reload and call mutations, and 174 mutations in the arithmetic and
scratch stores. The column run used the same `RV32Leaf`
and `RV32Memory` definitions throughout; the unrelated block validator was
rebuilt during that run. No claim of one clean mutation run at this pin.
The next two jump tables sit in a separate read-only `PT_LOAD` at
`0x600742d4` (file offset `0x14114`, length `0x130`), not in the executable
fetch segment. This replay makes no assumption about their targets.

### Lane index arithmetic, offline only

At `7bd4a43` a fresh `bash scripts/check_upstream.sh --rv32` passed with
500 printed roots. The authorized path now reaches `0x60062f5c` after
16 more instructions. The multiplier reloaded from `sp + 372` survived
the spills and scratch write. For every UInt32 the high product with
`0xcccccccd` shifted right twice is division by five, and the wrapped
multiply-add gives eight times the remainder. Changing the multiplier
to `0xcccccccc` fails at five. A separate targeted run rejected one
low-bit instruction mutation at each of the 16 sites. No table lookup
or further scratch update is part of this acceptance.

### Read-only rotation dispatch, offline cutpoint

At `93993d5`, a fresh `bash scripts/check_upstream.sh --rv32` passed with
510 printed roots. The ELF hash for text and table matched. At file offset
`0x14194` the R-only segment supplies 22 little-endian addresses starting at
`0x60074354`. `linkedRho` checks execution from `0x600635d6` to `0x60063660`
for lanes 1 to 22 given the stack table pointer and word permission.
`linkedRhoDefault` covers lanes 23 and 24 given the live lane offset. Both
produce the specified rotation in x27, exact temporary registers and unchanged
data. The ROM read checks all four bytes against the writable map. The model
does not grant stores to the table. The intervening path from `0x60062f5c`
is not proved. This is not a trace from device entry to the switch.

A separate targeted run accepted all four original certificates, then
rejected bit 1 flipped in each of 22 targets and bit 0 flipped at each of
55 instruction starts. `python3 -B scripts/test_rv32_target.py` passed 15
tests. The validator's Lake build passed 487 jobs, including its 983 pure
and 16 LRAT audit roots. All six new validator roots used at most `propext`
and `Quot.sound`.

### First lane-one byte, offline continuation

Using the same validator in an isolated build, the three new modules passed
Lean with warnings as errors and eight audited roots. `validate_rv32_ack.py
--bridge` rechecked `linkedDispatch` through another 11 modeled instructions
to `0x60062f74`. Word 368 contains byte 8 of the represented arena. The stack
table pointer at offset 20 survived setup, the intervening spills, scratch
write and new byte spill. The continuation still recovers `keygenF input`.
Seven instruction mutations were rejected separately. This incremental
check is not another clean replay of all dependencies.

### Lane-one rotation selection, offline continuation

At validator `93993d5`, `bash scripts/check_upstream.sh --rv32` passed in a
fresh directory with 536 printed roots. The previous interrupted replay is
not counted. `linkedDispatch` now lifts the previous successful traces to
mapped execution, with explicit word protection for the ROM table. The
authorized branch reaches `0x60063660` through 872 more modeled instructions
and the nine-step table dispatch for lane one. The pointer proof checks all
24 lanes times 87 reads, including the wraparound columns. Only lane one is
connected to dispatcher entry. The 83 stack stores preserve the first spill,
table base, multiplier word and represented arena. Four reads stay in registers.
The separate targeted mutation run rejected 524 distinct changed instruction
starts from `0x60062f74` to `0x600635d6` (exclusive), using the matching
isolated validator. This is not a full replay of earlier mutations.

### Lane-one theta, offline continuation

At validator `93993d5`, a fresh `bash scripts/check_upstream.sh --rv32`
passed through `0x60063900` with 554 printed roots. The 26-step destination and range check uses
the original bound 8167 from the frame. The subsequent 246 instructions
assemble the 88 bytes and produce the exact two halves of `theta` for lane
one. `PiIndex.piDst` covers all 25 indices given its operand hypotheses.
Only lane one is linked here. The first simplification attempt pulled in
`Classical.choice` via order instances. Specializing each stack lookup and
restricting the rewrite set removed that dependency. Targeted mutations
flipping bit zero at the 268 distinct instruction starts in
`[0x60063660,0x60063900)` all failed their corresponding byte certificate.
These are checks of the RAM layout fixture, not evidence of physical execution.

### Lane-one rotation and scratch write, offline continuation

With validator `7940e71b7ef9ff9881049856e8b8bbc199cabf7d`, a fresh
`bash scripts/check_upstream.sh --rv32` passed with 568 printed roots.
The approved path reaches `0x60062f18` after six selection instructions,
18 rotation and address instructions, and 64 modeled steps for eight byte
stores and seven runtime calls. `PiPointer.saved` traces the reloaded arena
pointer through the intervening stack spills. `PiWrite.advance` identifies
the entire updated arena, not just its eight changed positions. The source
continuation now starts at lane two. No remaining loop iterations, round
completion or board execution are implied by this checkpoint.

The targeted low-bit mutation run rejected six selection, 18 rotation and
36 store-site instruction changes. These are individual byte certificates.
The Sail replay passed 26 printed roots including the backward jump action
with an abstract jump hook. The JAL compiler extension was checked separately
from the firmware generator. Its repository-wide turbo-lean audit reported
3,448 audited declarations, zero vacuous or trivial, and 451 warnings.

### First complete theta, rho and pi stage, offline continuation

At `7940e71`, `bash scripts/check_upstream.sh --rv32` passed in a fresh
directory with 593 printed roots. The ELF is still the RAM layout fixture.
`PiSweep.refines` inducts over the remaining nonzero lanes, not a sampled
message. Each iteration establishes the four stack slots, register counters,
and the full arena relation for the next iteration or takes the exit after
lane 24. `PiView` proves the 88-byte remapping. `PiAllRotations` handles
both half orders for arbitrary words. The linked proof covers all 22 ROM
entries and both fallback lanes on the authorized path. Eleven targeted
low-bit changes at the backedge instruction starts were rejected. Earlier
mutation batches were not rerun here.

`linkedDispatch` reaches `0x60063910` with the complete first `trp` result.
`PiSweep.resume` continues in Lean from `chiF`, not from a fresh input. This
does not establish the remaining round code, a physical trace, or an ABI
return. The proof preserves the stack slots needed for this loop, not all
words that the enclosing round or eventual caller might need.

### First linked chi stage, 2026-12-13

`bash scripts/check_upstream.sh --rv32` exited zero in a fresh verification
directory with 622 printed axiom reports, including `linkedDispatch`.
Lean 4.36.0, lean-native `7940e71b7ef9ff9881049856e8b8bbc199cabf7d`,
lean-sphincs `a6d1db60a25539857124079b45ddc0c08d9fca65`, layout ELF SHA-256
`32c56c704bd4bc2dff26d2b907eac83477302af864c4b821295cf49c305f0f5b`.
The upstream main fetches were unchanged, including turbo-lean
`c1fe38dc82383c644da1af001b3819d4921bf844`.

The proof now reaches `0x60063f14` with the exact first `chiF` arena and
the five saved lane-zero words used by iota. The peeled lane takes 362
modeled instructions and the other 24 take 381 each. This is not a timing
measurement. `ChiSweep.resume` continues in Lean from the modeled arena.
The earlier lane-one specializations for theta, rho and pi were removed in
favor of the induction over the whole loop.

Targeted negative checks flipped the low bit at each instruction start in
`[0x60063910,0x60063f14)`: 176 head reads and calculations, 58 head-store
instructions and 253 loop instructions. All 487 altered certificates were
rejected. The positive bridge accepted the unchanged ELF. Earlier mutation
batches were not repeated. The round counter, constant selection, remaining
native execution and silicon behavior are not established by this receipt.

### First linked Keccak round, 2026-12-13

Same pins and ELF as the chi receipt. `bash scripts/check_upstream.sh --rv32`
exited zero with 659 printed axiom reports in a fresh verification directory.
`linkedDispatch` now reaches `0x6006258e` after completing round index 0
on the authorized branch. The arena agrees with theta, rho, pi, chi and
iota in the Lean implementation. The next live counter is 1. The source
continuation still runs the remaining 23 rounds and the rest of keygen in Lean.

The proof carries the actual counter and table base from the function setup
through the spills. `Iota.refines` covers all 24 round indices when given
their corresponding inputs, including the two fallback cases and the path
that reloads the low half from stack offset 4. Both 88-byte ROM tables must
be protected. Four reused bytes are unchanged by every `rcF` constant.
Targeted tests accepted the six original iota certificates and rejected
182 low-bit instruction mutations and 22 low-bit ROM target mutations.
This is not a full native permutation, ABI return or hardware execution.

### 2026-12-13: linked permutation and return to sponge

With Lean 4.36.0, lean-native `7940e71b7ef9ff9881049856e8b8bbc199cabf7d`
and lean-sphincs `a6d1db60a25539857124079b45ddc0c08d9fca65`, a fresh
`bash scripts/check_upstream.sh --rv32` passed (649 printed axiom reports,
at most `propext` and `Quot.sound`). The RAM-only layout fixture SHA256 is
`32c56c704bd4bc2dff26d2b907eac83477302af864c4b821295cf49c305f0f5b`.
The original return certificate passed. Flipping bit zero at each of the
17 instruction starts in `[0x6006258a,0x6006258e)` and
`[0x600640b2,0x600640ec)` separately rejected all 17 variants.

`Permutation.refines` inducts over the remaining rounds for an arbitrary
represented buffer. `Permutation.call` composes setup, 24 rounds and return
under the stated stack and ROM conditions. `linkedDispatch` reaches the
sponge at `0x600657ea` on authorization with the exact arena, stack pointer,
arena pointer and 13 saved registers restored. The source continuation now
starts at squeeze. The proof does not cover gp/tp, arbitrary other memory,
the remaining key generation, signing, model fidelity or physical execution.

### 2026-12-13: linked 50-byte squeeze

At validator `01220da308c81afe0b9fd3bd966168ef15cb1413` and the same
scheme and ELF as the preceding permutation check, a fresh
`bash scripts/check_upstream.sh --rv32` passed with 678 printed axiom
reports. The script now also runs `scripts/check_squeeze_bytes.py` in
the fresh proof environment. The kernel accepted the original five code
predicates and proved each false after flipping the first bit of each
instruction separately: setup 20, reads 47, last byte 11, packing 23,
store and backedge 11. Both paths of the signed branch are included.

`SqueezeLoop.linked` reaches `0x60065954` with the exact represented
result of `squeezeF`. The saved destination and length are recovered from
the original key generation call. No assumption supplies the output bytes.
The scratch word at stack offset 24 is separated from the arena and the
loop's live words at offsets 16 and 20. This does not yet justify reading
the outer save words on return. No device was booted or modified.

### 2026-12-13: linked first sponge return

`bash scripts/check_upstream.sh --rv32` passed with 689 printed axiom
reports and 128 rejected instruction mutations, including all 16 epilogue
instructions. The layout ELF SHA256 remains
`32c56c704bd4bc2dff26d2b907eac83477302af864c4b821295cf49c305f0f5b`.
`SpongeScope.resume` derives the intact save words from the actual inner
run restricted to writable memory below `0x611fff8c` in the fixture.
The restriction begins only after the outer dispatch, not on refusals.
Mapped widening requires the ROM bytes to be non-writable. The model
returns to `0x60070dd8` with the exact sponge result, not a proof of
physical isolation, whole-keygen execution or clearing of stack residues.

### 2026-12-13: first leaf address and WOTS seed call

At the same layout ELF and PR 240 validator, `bash scripts/check_upstream.sh
--rv32` passed with 709 axiom reports. The linked branch advances another
3,649 instructions to `0x600640ee`, this time with sponge stack pointer
`0x611fff30`. `LeafSeed.enter` recovers the source continuation from the
post-copy arena. The destination offset comes from x22 preserved across
the address routine and all 32 byte copies. The clean replay rejected 529
low-bit instruction changes: 128 earlier sites, 52 leaf-entry sites, 320
copy sites and 29 call-site instructions. The three calls after seed
expansion are local certificates, not yet reachable from the proved prefix.
No board operations were performed.

### 2026-12-13: linked multi-block squeeze and WOTS seed return

`bash scripts/check_upstream.sh --rv32` passed from a fresh proof directory
with 729 printed axiom reports and 544 instruction mutation refutations.
The 15 additional checks exercise the cycle, resume and final move, including
five shared tail sites. These counts are checks, not unique PCs. Initial
generalizations of `SqueezeSetup.run` and `SqueezeTail.run` pulled in
`Classical.choice`; both were replaced before acceptance. The clean audit
uses only `propext` and `Quot.sound` or subsets. Upstream heads were
rechecked and unchanged. The validator and fixture pins above still apply.

`linkedShortSponge` abstracts the prepared input and destination rather than
assuming a keygen continuation inside the loop. Its two applications write
50 and 648 bytes. The latter consumes four full rate blocks and 104 bytes.
`SqueezeRestart.restart` preserves the output count, negated count and
offset guard in memory across the actual modeled permutation, rather than
assuming a register-only ABI also protects memory. `LeafSeed.resume` returns
to `0x6006a2c0`; the continuation applies to the actual post-call snapshot.
No device execution, persistent write or arbitrary-message signing is claimed.

### 2026-12-13: linked WOTS entry and first input byte

`bash scripts/check_upstream.sh --rv32` passed in a fresh proof directory:
755 printed axiom reports and 1,022 low-bit instruction mutations refuted.
The upstream heads and ELF digest were unchanged. From the 648-byte seed
return, the authorized path takes 577 modeled steps to `wotsChains`, 34 to
set up its frame and public-key mode, then 57 to encode index zero and move
the first byte. The continuation at `0x600661c0` starts `copyLoop` at one
on the actual arena snapshot. No hash iteration is included in this result.
The independent 40-byte post-chain copy and domain-one hash call checks do
not establish reachability. The last copy block is 36 rather than 32 bytes;
its final instruction mutation must use block 39, not an out-of-range index.

### 2026-12-13: complete first WOTS window and chain hash invocation

Fresh `bash scripts/check_upstream.sh --rv32`: 780 printed axiom reports,
1,325 low-bit mutations refuted. Same ELF, pinned compiler and upstream
revisions. `linkedDispatch` extends the prior path by 356 instructions
through the call to `chainF`, 30 for its frame and active setup, and 51
for the address word and sponge call. The nine pointer spills read from
post-spill memory; the proof checks separation from the arena and other
saved slots. The 246-byte `chainF___redArg` symbol is bound at `0x60065976`.
The back edge and epilogue have standalone byte checks. This checkpoint
does not yet prove the domain-one sponge returns or execute on silicon.

### 2026-12-13: first linked WOTS chain return

Fresh `bash scripts/check_upstream.sh --rv32`: 793 printed axiom reports,
1,325 instruction mutations refuted. Same ELF and upstream pins. The two
short absorb profiles share the lane, permutation and squeeze proofs. The
domain-one path takes 5,589 modeled instructions for lanes 1 through 16,
including the partial lane at offset 56. `ChainLoop.run` uses the linked
sponge proof at each of 15 steps, not an assumed hash return. The resulting
arena still requires copying `[740,758)` back to `[3240,3258)` before the
next chain. No hardware run or timing measurement.

### 2026-12-13: reusable chain result and first copy-back

Fresh `bash scripts/check_upstream.sh --rv32`: 805 printed axiom reports,
1,521 instruction mutations refuted. Same ELF, compiler and upstream pins.
`ChainLoop.refines` covers a represented arena at the fixed layout, public
chain bounds 0 and 15 and arbitrary caller link, given the linked short
sponge execution. `linkedDispatch` supplies that execution. `WotsBack.advance`
composes 22, 171 and 147 steps, including all 18 stores and the branch to
`0x600666f8`. The continuation now takes the final snapshot directly; there
is no deferred source-level copy. The remaining 35 chains use a different
guarded loop. This is a RAM fixture proof, not a physical signing result.

### 2026-12-13: first leaf public chains to full-block hash entry

Fresh `bash scripts/check_upstream.sh --rv32`: 853 printed axiom reports,
2,067 instruction mutations refuted. Same RAM-only layout ELF, compiler and
upstream pins. `linkedDispatch` now supplies the linked chain execution to
`WotsComplete.run` for all 35 remaining public-key chains. The guarded
copy-back takes 358 instructions per chain. The loop exits to `0x6006a2e2`
with all 36 chains complete, each with 15 hashes. `LeafFinal.advance` takes
1,303 steps to the 688-byte hash call, then `WholeCall.enter` takes 2,456
steps through clearing and the first nonfinal call to `0x600640ee`.
This does not prove a leaf digest, key generation, signing or silicon execution.

### 2026-12-13: full-block lane zero

Fresh `bash scripts/check_upstream.sh --rv32`: 886 printed axiom reports,
2,215 instruction mutations refuted. Same RAM-only ELF and pins. The
nonfinal path uses compact adds and a different register allocation.
`WholeHead.advance`, `WholeLane.advance` and `WholeStore.advance` compose
157, 171 and 86 instructions from `0x600640ee` through `0x60064760`.
The arena update is the exact lane-zero XOR, not a zero-state assumption.
`WholeResume.resume` separately checks the five offsets given a permutation
return. It does not by itself establish the return or the leaf hash.

### 2026-12-13: five full blocks of the first leaf hash

Fresh `bash scripts/check_upstream.sh --rv32`: 925 printed axiom reports,
2,353 instruction mutations refuted. Same RAM-only layout and pins.
`FullBlock.run` takes 6,349 modeled instructions per XOR: 414 for lane
zero, 14 to enter the loop, 16 times 369, then 17 to return. Each block
then executes the permutation and resumes the caller. `FullBlocks.first`
preserves bytes outside `LeafSeed.inner` relative to the cleared frame.
The remaining eight bytes, padding and digest return are not executed here.

### 2026-12-13: first leaf digest returned

Fresh `bash scripts/check_upstream.sh --rv32`: 958 printed axiom reports,
2,353 instruction mutations refuted. Same RAM-only layout and pins.
`FullLoop.iterate` shares the 16-lane induction across full and final blocks.
The final XOR takes 488 + 14 + 16 × 299 + 17 = 5,303 modeled instructions.
`ResidualMask` rejects a SHAKE tag and a missing terminal bit for every
input. The slice proof uses cancellation, not classical choice. The linked
dispatcher reaches `0x6006a814` with the exact arena after the leaf sponge,
including `[28648,28666)`. This is not a complete keygen or silicon result.

### 2026-12-13: all public leaves and levels entry

Fresh `bash scripts/check_upstream.sh --rv32`: 982 printed axiom reports,
2,399 instruction mutations refuted. Same RAM-only layout and pins.
`linkedDispatch` now supplies the indexed address, expansion, WOTS chains
and digest executions to `LeavesLoop.run`. For an authorized request it
reaches `0x60070df0` after 1,024 leaves, then `0x600695f4` after the
28-instruction call and frame setup. The represented arena agrees with
`leavesF` including `[28648,47080)`. No parent execution, silicon result
or hardware timing is claimed by this checkpoint.

### 2026-12-13: linked Merkle root

Fresh `bash scripts/check_upstream.sh --rv32`: 1,034 printed axiom reports,
3,047 instruction mutations refuted. Same RAM-only layout and pins. The
increment of 648 mutations covers the level loop, parent calls, root copy
and return. `LevelRange.step` and `bounds` justify all ten row transitions,
including the final width of one. `ParentLoop.run` uses the real four-byte
tail of the 76-byte hash, not the SHAKE or WOTS padding case. `LevelsAll.run`
returns at `0x60070e06` with the exact `levelsF` arena, including the root
at offset 610. This result stops before the eight root-extension hashes.

### 2026-12-13: linked key generation through signer entry

Fresh `bash scripts/check_upstream.sh --rv32` exited zero: 1,063 printed
axiom reports, 6,584 instruction mutations refuted. The 3,537 additional
mutations cover root extension and return. RAM-only layout ELF SHA-256
`32c56c704bd4bc2dff26d2b907eac83477302af864c4b821295cf49c305f0f5b`.
Upstream main revisions rechecked: lean-sphincs `a6d1db60a25539857124079b45ddc0c08d9fca65`,
lean-native `b393177b82659de01014e83f2f5b37c35ff841f2`, turbo-lean
`c1fe38dc82383c644da1af001b3819d4921bf844`. Build pins unchanged.

The authorized branch of `linkedDispatch` runs the full linked `keygenF`
body and reaches `signF` at `0x6006a83a`. `SignerEntry.advance` derives
the success flag from the represented arena, not a hypothesis about a
successful return. `KeygenKeep` tracks the caller's saved bytes across
the tree and eight root-extension rounds. The proof does not yet track
`gp` and `tp` across the full path, execute the signer or establish that
the partial RV32 model matches silicon. No board operation was performed.

### Constructive verifier experiment, not part of acceptance

At upstream `a6d1db60a25539857124079b45ddc0c08d9fca65`, printing the axioms
of `leanSphincs.Spec.verify` itself reports `Classical.choice`, `propext` and
`Quot.sound`. In a separate worktree, replacing `pure (M == root)` with
`pure (decide (M = root))` in `Scheme/Spec.lean` and `Proof/Spec/Twin.lean`
and restating the digest comparison in `Proof/Spec/BridgeVerify.lean` removed
`Classical.choice` from this definition. The root tests agree by
`Bool.beq_eq_decide_eq`; the old test is not imported into the candidate
proof. With the candidate scheme, a fresh downstream compilation checked
the whole verifier simulation and a version of `release_upstream` concluding
`simulateQ oracle (leanSphincs.Spec.verify keys.1 demoMessage signature) = true`
within the restricted axiom set. The pinned checkout and the accepted
`release_upstream` statement are unchanged.

The candidate is `ethereum/lean-sphincs#100`, head
`fea4f66742b3b7f4a73436d169e38093397ede3f` in `Th0rgal/lean-sphincs`. The
upstream `lake build` passed 8,203 jobs, including `AxiomsCheck` and
`StatementsCheck`. The repository consistency check passed with pycryptodome
3.23.0. Upstream's full security proofs allow `Classical.choice`; the tighter
check here concerns `Spec.verify` and its downstream use, not all of upstream.

`scripts/check_upstream.sh --constructive-verifier` selects only the exact
candidate in `../sphincs-constructive` and builds the additional module
`verification/UpstreamRelease.lean` in a fresh directory. It audits the
imported verifier itself, its simulation for every key, message and signature,
and `release_verified` for the fixed demo with the existing release premise.
Checking this module separately against the original pin fails at the final
comparison. No variant of that failure is accepted. The default check and
vendored Python oracle remain on `a6d1db6`.

`bash scripts/check_upstream.sh --constructive-verifier --rv32` passed with
295 audited roots, including the three extra verifier checks and the seven
linked fixture roots. `bash scripts/check_upstream.sh` independently passed
the 42 common mathematical roots on the original pin. PR 100 is open and
unmerged at this checkpoint. The full scheme build above was local, not a
claim about hosted CI.

`layout.elf` SHA256 `32c56c704bd4bc2dff26d2b907eac83477302af864c4b821295cf49c305f0f5b`,
`l_LeanKey_Fast_Journal_target` at PC `0x60074090`, file offset `0x13ed0`,
`33b5a5008280` (`sltu a0,a1,a0; c.jr ra`). `linkedTarget` and
`LeanKey.Machine.update_high` reported only `propext, Quot.sound`.
`LeanKey.Machine.interrupted_selection` passed the same audit. For a valid
nonexhausted pair, arbitrary damage to the selected slot with its peer intact
and a coherent readback either leaves both slots unchanged with zero ack or
advances exactly one with the new count acknowledged.
Reversed operands and a link-writing return failed the kernel certificate.
Five mapping tests rejected writable text, aliasing, duplicate mappings,
zero-fill and wrapping extents. Goodall's engineering review motivated
rebuilding imports and reading symbols from the same byte snapshot.

`l_LeanKey_Fast_Journal_acknowledge` at PC `0x60074058`, offset `0x13e98`,
56 bytes in that ELF. `linkedAck` uses 14 steps for right < left, otherwise
15, including the return. `exact_result` covers all five UInt32 arguments,
even invalid inputs and wraparound. `selected_torn_result` composes selector
execution with acknowledgement under the stated handoff and recovery conditions.
The caller supplies readback words: no storage access is proved. All ten
printed roots used only `propext, Quot.sound`. Rejected byte changes at
offsets 3, 21, 28, 44 and 55 check identity, not semantic inequivalence.
Separately, replacing OR with AND acknowledges a wrong ticket on both paths
(`mutant_rejected`). Compiler proof build, lint and Turbo audit-spec passed.

**The helper is not the call site.** LLVM inlined acknowledgement into
`l_LeanKey_Fast_completeDemo`. The separate `inline_refines` proof uses the
66 bytes at file offset `0x14026`, PC `[0x600741e6,0x60074228)`. Both paths
take 18 instructions. At exit a0 is the saved arena address from s0, a1 and
a2 are unchanged, a3 is the recovered count and a4 the exact acknowledgement.
The checker rejects mutations at inline offsets 12, 42 and 58. `hybrid_output`
uses those resulting scalar registers to run **source-level** `finishDemo` and
derives the upstream disclosure rule for every returned byte. It assumes the
coherent path, ABI inputs and matching arena contents. It does not cover the
preceding coherence test, stack restore, tail call or compiled `finishDemo`.

Python and readelf still select the symbol and mapping. The theorem assumes
the fetched bytes, register ABI and trap-free partial ISA semantics. It does
not establish the caller, subsequent fetch, load process or Sail equivalence.
The Sail investigation targets `riscv/sail-riscv` at
`f352d8b70e2ad3d0796c3771c57a42f60138057a` with Sail 0.20.3, not the
existing RV64 bridge. **Never install this RAM-storage fixture.**

PR 231 head `5904815` passed hosted blocking and audit-spec checks. The local
`lake build LeanNativeProofs` passed, but local Turbo `pr-verify` rejected
the unchanged negative test `LeanNative.Tests.AxiomConeTests.coneProbeAxiom`.
No exception was added to the verifier.

## Full fixed-buffer signing against the local Lean scheme

`Spec.Fast.keyed_sign` covers every initial arena, including bounded search
failure. `Spec.Fast.layers_spec` composes the two 742-byte lower layers and
the 976-byte top layer with the 3,186-byte prefix. `Journal.complete_spec`
connects signing to `completeDemo` and `Journal.release_exact` proves length,
exact output and local verification for any released reply. The mutation test
rejects returning only 5,502 bytes, omitting the surrogate suffix.

This is a source theorem about the local port, not an equivalence proof to the
upstream oracle monad, a firmware compiler proof, a storage guarantee or a
physical execution. It does not show the adapter sampled a genuine button
press or loaded the intended seed. No device I/O occurred in this check.

Lean 4.36.0, lean-native `b393177b82659de01014e83f2f5b37c35ff841f2`,
turbo-lean `c37b8c79c55054006e176c42d434d62c739fd94c`, lean-sphincs
`a6d1db60a25539857124079b45ddc0c08d9fca65`. `turbo-lean --max-memory-mb 4096
build --project-dir .` built 449 artifacts (`fd7c3d232a28..`). The audit
(`python3 scripts/axiom_audit.py --check`) passed 524 declarations within
`{propext, Quot.sound}`.

Exposing `lowerF` for the proof left all three offline artifact hashes
unchanged. `bash plugins/bao1x/offline/run.sh` passed the short RV32 tests
(57,790 text bytes), not a new complete signing run.

```text
b946ee8fa7b50681204627a3fc5dd1a7ac3e700eb2eb32de5f16baa15f72652a  signer.o
bda482223472cfabf00866fb78583a364fc3994eb6f4b89b8b1dbef304cf68a9  chain.elf
e1e753a657a49725f9140ab465e261aedcbf436153336f0ba0556aa51f45ced2  chain.bin
```

## Selected signature prefix and preservation

`Spec.Fast.Opening.selected_fors` assumes `KeyLayout` and a successful
`selected (randomizerF s)`. It proves the exact 3,186-byte randomizer plus
FORS prefix, the message for the next layer, a clear failure flag and preserved
key layout. `randomizer_frame` bounds writes even on retry and exhaustion.
`wots_sign_spec` now includes preservation outside scratch and destination on
success. None of these statements alone establishes a complete signature.

Turbo built 437 artifacts (`94fb80433647..`). The audit passed 505 declarations
within `{propext, Quot.sound}`. Only proofs and audit inventory changed. No
firmware was uploaded or booted during this check.

## Standard FORS composition

`Spec.Fast.Opening.fors_sign_spec` proves that for any input arena, tree and
leaf, the 18-byte compressed root and 3,168 opening bytes of `forsSignF` equal
local `LeanKey.forsSign` for the 16 ten-bit selections from bytes `[578,598)`.
It also bounds the modified regions, preserving the key, digest, randomizer
output and retained top tree. This does not prove that the caller supplied the
right digest or that the whole signer refines upstream. The kernel rejects an
eight-bit selection stride on a digest ending in `01`.

`turbo-lean --max-memory-mb 4096 build --project-dir .` built 437 artifacts
(`8a30a8b550fc..`). `python3 scripts/axiom_audit.py --check` passed 502
declarations within `{propext, Quot.sound}`. No firmware changes or device I/O.

## In-place FORS rows and authentication path

`Spec.Fast.Fors` checks the 18-byte leaf and 36-byte parent input strides,
domain-separated node addresses, preservation of unread input, and the path
loop through its final root copy. The path theorem assumes the current reference
row and correct address prefix. It does not yet compose all 16 openings.
An initial combined arithmetic goal introduced `Classical.propDecidable` via
`omega`; proving the two bounds separately removed it. Turbo built 431 artifacts
(`82de9d4f1a2d..`), the audit passed 494 declarations within `{propext, Quot.sound}`.

The short RV32 tests, linked adapter startup, journal admission and public probe
passed. The probe UF2 still matches the staged image. No device commands or full
signing run in this check. Exposing the FORS loops changed object and ELF identity
but not the flat signer bytes.

```text
b946ee8fa7b50681204627a3fc5dd1a7ac3e700eb2eb32de5f16baa15f72652a  signer.o
bda482223472cfabf00866fb78583a364fc3994eb6f4b89b8b1dbef304cf68a9  chain.elf
e1e753a657a49725f9140ab465e261aedcbf436153336f0ba0556aa51f45ced2  chain.bin
32c56c704bd4bc2dff26d2b907eac83477302af864c4b821295cf49c305f0f5b  layout.elf
```

## Standard key generation and first signing step

`Spec.Fast.Root` checks the exact seed expansion, kept tree, eight surrogate
hashes, key layout, clear flag and preservation of the 36-byte message for
arbitrary initial arena contents. `public_key` and `keyed_selection` compare
the public key and subsequent bounded search with the local Lean reference.
This does not prove upstream equivalence, complete signature assembly or execution
on the board. The 425-artifact turbo build (`4c47bda35c77..`) passed, as did
`python3 scripts/axiom_audit.py --check` for 488 declarations with only
`propext` and `Quot.sound`.

Fetched all three upstream main branches, unchanged from the pins below.
After exposing `extendRoot`, the short RV32, adapter and public probe scripts
passed. The signer object, ELF and flat image match the Merkle leaves receipt;
the RAM fixture ELF matches the linked startup receipt. The probe UF2 still hashes
to `ccbe97c51e3c3c3098125d14c453a5ebefc5abbc7e7948ebd6073ac7b55f53e1`.
No device interaction, boot or repeat upload.

## Linked startup and journal admission

`bash plugins/bao1x/offline/adapter.sh` passed with `adapter.o` SHA256
`249b9484b71bcdbda92fc94ddf03a8b2c36c6e0c9c3d34dd21d32ca7b182d1e9` and RAM-only
`layout.elf` SHA256 `45dae5970c512f3c59d252e6408c2ca878ad3cc780805a0b3a6d52c4eb905fc0`.
LLVM 18 reports 82180 text, 0 data, 67816 BSS. No unresolved symbols or relocations.
Unicorn reached the adapter from `0x60060300` with `mtvec=0x60060380`, cleared BSS
and `sp=0x611ffff0`. With intercepted USB and button calls, blank and exhausted
records failed closed with the arena wiped. The final ticket reached signer entry
after one commit and two reads through the linked C journal and Lean codec.
No crypto execution in this check, no board access and no durable storage claim.

Xous `19bdc46729c7c8ebe8842d3573f9146632ad0a5a`, `libs/bao1x-api/src/offsets/common.rs`
and `signatures.rs` place the bare-metal header at `0x60060000` and the kernel header
at `0x600a0000 - 768`. Reserve both. A negative relink without `-z max-page-size=4`
produced a read-only ELF header LOAD at `0x60060000`, rejected by `layout.py`.
This finding concerns ELF mappings, not evidence that a UF2 writer overwrote a header.

## Merkle parent rows and root

`tree_spec` composes leaf generation, address framing, the pairwise hash loop and
root copy. It establishes `Packed` for `path_spec` for power-of-two widths in
the bounded arena. This is relative to the local Lean scheme, not a proof of the
surrogate extension, full signer or target binary. Build: 419 artifacts, interface
`210ba496153d..`. Audit: 479 declarations within `{propext, Quot.sound}`.
No new full emulator result: the interrupted runs of adapter ELF `c5ab6d60..`
did not produce a verified signature. No physical writes.

## Merkle leaves and authentication paths

Updated lean-sphincs to `a6d1db60a25539857124079b45ddc0c08d9fca65` (CI changes
only, six pinned file hashes unchanged). Used lean-native
`b393177b82659de01014e83f2f5b37c35ff841f2` and turbo-lean
`c37b8c79c55054006e176c42d434d62c739fd94c` (release binary SHA256
`c1c1eacacd59047fd514fc0a9dc4ab7862ba422fe387308b2d3523194ba5ceb9`).
Turbo built 419 artifacts (`7a9797d6ba76..`). The audit passed 474 declarations
within `{propext, Quot.sound}`. `leaves_spec` supplies the bottom row;
`path_spec` needs all rows already packed. The parent builder connecting these
theorems is not yet proved. No physical device interaction.

`run.sh` and `adapter.sh` passed the short RV32 checks, including 512 bit flips,
33 interrupted record writes and the simulated trap wipe. The flat image changed
after exposing the tree loops. Earlier full signing results do not cover this build.

```text
8cc9516220d3d4a52ffbc27d1b4fe87b7e72e1b4b99311a536942c823eeed7f3  signer.o
e1e753a657a49725f9140ab465e261aedcbf436153336f0ba0556aa51f45ced2  chain.bin
133f18dfc12eac86a8466a5119540326b4a067ab255b0f14d453c31c31437030  chain.elf
```

## WOTS+C refinement

`Spec.Fast.Wots` proves the single-slot frame, in-place 36-chain loop, SHAKE starts,
counter prefix, signature copy, compression and reference verification. The signer
theorem requires a clear error flag and a destination at or above 4096 with room for
652 bytes. Failure is observed as `none`, not a statement that old bytes are absent.
The public-key theorem also frames unrelated bytes above sponge scratch. The proofs
are about the Lean source, not a proof of firmware execution or upstream equivalence.

Turbo-lean built 407 artifacts (`c3ee3d4b1c42..`). `python3 scripts/axiom_audit.py --check`
passed 468 declarations within `{propext, Quot.sound}`. After exposing the region and
chain loop to proofs, `run.sh` passed the short checks; the flat binary still matches
the earlier signing experiment. Do not equate the new object and ELF with the old ones.
`digest.sh` matched `digits-digest.log` byte for byte. `wots-adapter.log` records the
relinked adapter, block and trap tests. No new long run or board interaction.

```text
edf6174edaa549b529d6f196cf2b798fbb8c93e0a6103c6a7c46bb575160ef8e  signer.o
a376b105e7c42ac1775d63729d2022278b5e7ced6b1ebad55ef7a496df1cfa48  chain.bin
f008a9f018b86ed23267e2b7cac9acb5af698d8222ce7788619ca06ef23d22a3  chain.elf
```

## WOTS counter and search boundary checks

`Spec.Fast.Digits` proves the 62-byte WOTS+C preimage, 36 nibble weights, bounded
accumulation and the least qualifying counter from any UInt32 starting value.
`wots_counter_spec` starts at zero from the actual arena address and message. Its
success case identifies the digest presented to `wotsValues` and the counter prefix;
the 36-chain computation itself is still explicit in the conclusion. Failure sets
byte 646. This is a refinement of the local mathematical port, not a timing bound.

Upstream main revisions fetched unchanged from the tool pins below. Turbo-lean built
401 artifacts (`c7daaeb2e978..`); 461 declarations audited within `{propext, Quot.sound}`.
`run.sh` passed with unchanged `signer.o`, `chain.bin` and `chain.elf` hashes as in the
randomizer receipt. No long signing run repeated. `digits-digest.log` identifies the
separate RV32 test image from `digest.sh`. In addition to digit weights and the two
randomizer outcomes, the WOTS probes start at 4294967294, with message integers 0,
33 and 61. The pinned Python oracle gives digit sums (312,238), (340,254) and (237,340)
respectively. Both successful signatures matched all 652 bytes. No hardware I/O.

## Public fixture journal blocks

Turbo-lean built 395 artifacts (`25ec3c224bf8..`), 452 declarations passed the audit
within `{propext, Quot.sound}`. `offline/run.sh` passed with unchanged `signer.o`,
`chain.bin` and `chain.elf` hashes listed under standard randomizer refinement.
`offline/adapter.sh` additionally links the Lean codec from `Journal.bc` into the
relocatable adapter, not the flat signer. See `record-adapter.log` for the object and
test image hashes. A first version using `~~~` failed the unresolved-symbol gate
(`lean_native_rt_uint32_complement`); XOR with all ones needs no added runtime.

The simulated block backend never enters the adapter. The reader rejects blank,
swapped and invalid records. The codec alone cannot detect an old valid pair or
prevent a smaller valid ticket being written; only the serialized device protocol
selects the next ticket. Physical slots, provisioning, durable completion, isolation
and non-rollback are not established. No device I/O was performed.

## EP0 ownership follow-up

Compared `libs/bao1x-hal/src/usb/driver.rs` at Xous `19bdc46729c7c8ebe8842d3573f9146632ad0a5a`
(`control_status_trb`, `EventTransfer`, PEI 0) with the polling adapter. The new
adapter requires exact successful data and status events before reusing EP0 memory.
`ep0-usb.log` contains 45 simulated checks including 32 alternating control reads and
writes through ring wrap, overlap before and after the data event, and invalid completions.
`ep0-adapter.log` covers relocatable linking and simulated trap cleanup. SHA-256 of
`adapter.o`: `4fd526ecc9cd70eefc2a96f979da2dd2338b905167a04f5cfb258120894161d4`.
This does not establish hardware event semantics, reset quiescence or enumeration.

## Standard randomizer refinement

`Spec.Fast.randomizer_spec` connects `randomizerF` to the local mathematical
`LeanKey.randomizer` for the standard profile given the arena key fields and a clear
error flag. It covers the actual 128-byte preimage, 132-byte candidate digest,
first success with all indices, carry modulo 2^144 and exhaustion. This is not a
proof of key generation, the rest of `signF`, constant time or upstream equivalence.
`refute_lost_carry` rejects incrementing only the low byte at 255.

With the pins below, turbo-lean built 395 artifacts (interface `3b1eea3ef404..`);
`python3 scripts/axiom_audit.py --check` passed 449 declarations within
`{propext, Quot.sound}`. `bash plugins/bao1x/offline/run.sh` passed the short RV32
checks. Exposing `incrementR` and `selectF` for the proofs left all three SHA-256
digests unchanged from the previously exercised build. No new long run or board test.

```text
a42e09f61f29f38b5d50790c25fb7a5ebb63a6452f6ad912e6501c6ef1d4ef66  signer.o
a376b105e7c42ac1775d63729d2022278b5e7ced6b1ebad55ef7a496df1cfa48  chain.bin
0ac74186ea213f9463a507e53a46ec4efaa867f3552c13e546b223a2ab8e7bb4  chain.elf
```

## Clean replay and updated tooling

Reviewed turbo-lean `559cef17..a12eab728b13933fe64d055145c47074330ed6ba`: retries for
transient idempotent CAS failures and a regression test, no lowering or kernel change.
`cargo build --locked --release --offline -j 4` produced `turbo-lean 0.1.0 (a12eab72)`
SHA-256 `3864578260dcd7bf42d28e3c9451525652881bf4786e4219fd4491b1be75b043`.
Unchanged upstream: lean-native `b393177b82659de01014e83f2f5b37c35ff841f2`,
lean-sphincs `f074aa8c807d3bab6230e79014761469d35a54ca`.

New local clone at `234dda7e7887903ca96e4c11f419da000ce4d7c1`, empty `TURBO_LEAN_HOME`,
Lean 4.36.0, `turbo-lean --max-memory-mb 4096 build --project-dir .`:

```text
[turbo-lean] BUILT & CACHED leankey (379 artifacts, interface_hash=0c137ab52535.., 22282 ms)
python3 scripts/axiom_audit.py --check
axiom audit: 442 declarations, axioms within {Quot.sound, propext}
```

No public CAS upload. `pc13-{usb,adapter,device}.log` record the follow-up HAL tests.
See `../dabao-identification.md` for the board design constraint.

## Composed RV32 fixture and cancellation

`78a03de38f2c4c3aad22331bc7fe20c4d2a1a195`, `adapter-qemu.log`: `adapter_qemu.sh`
executed the actual `device.o` and `signer.o` together in an RV32 Linux ELF, not `crt0`
or the real USB driver. The button, journal, transport and host syscalls are test code.
Exact upstream result, independent verification, before/after arena checks, 896 bytes
touched on a 4096-byte prefilled stack. This is one watermark, not a bound. The test ELF
has 74696 text/constant bytes and 75303 BSS bytes including the captured reply and test
stack. No unresolved symbols or final relocations. Wall time 780.691 s is not silicon time.
The subsequent context proof and passing the sampled confirmation result to Lean preserved
both object hashes. The 438-declaration audit and offline short RV32 suite passed.

`cancel-usb.log` exercises 34 controller cases. Late traffic before the first doorbell
stops submission; cancellation while pending, between chunks or on falling DTR permits the
first 512 bytes only. `cancel-device.log`, `cancel-adapter.log` and `cancel-cli.log` cover
the simulated arm64 adapter, RV32 relocatable object and nine CLI tests. See Q2 triage.

## Digest refinement

`digest_spec`, `layer_positions` and `standard_cutoff` cover the fast digest and standard
profile admission decision. Build and audit passed for 432 declarations. Making `forsIndex`
visible for the proof preserved the exact compiled `signer.o` SHA-256
`a42e09f61f29f38b5d50790c25fb7a5ebb63a6452f6ad912e6501c6ef1d4ef66` and signer flat
`a376b105e7c42ac1775d63729d2022278b5e7ced6b1ebad55ef7a496df1cfa48`. The separate
`bash plugins/bao1x/offline/digest.sh` image in `digest-rv.log` exposes the intermediate
operations for direct comparison, not for deployment. Input framing and first-match
search remain separate proof obligations.

## Coherent journal QEMU and lifetime proof

`6ed2a9028e6abc6967cc95cab5a502be35ab8a7d` passed the same complete RV32 fixture
(`torn-qemu.log`, 498.308 seconds) after adding pre-state checks. The extracted `.image`
matched `a376b105e7c42ac1775d63729d2022278b5e7ced6b1ebad55ef7a496df1cfa48`.
The 5646-byte output was identical to the earlier optimized run. Neither wrapper tests a HAL.
The older `c2c8860` `finishDemo` QEMU run (session 23060, flat `dc71266a99b8ce438f4e1115bcfda9c285aef25e8e91c48c8c7f04279d643ef8`,
wrapper `1a0c2787d5413a8bc851ae8215f2ba403bb0be4f656252a64f74d4577a0896f5`) timed out
at 1800 seconds, exit 124, zero output bytes. No rerun.

The subsequent `History` proof counts every entry into signing independently of outcome.
A cut before entry may leave the target slot arbitrary; an invalid pair cannot enable a
later step. `final_attempt` exhibits the published message in a 65536-byte arena, admits
one last attempt from 339999 and excludes two. This assumes one serialized invocation
per durable acknowledgement and no external modifications. It does not derive those
assumptions from the C adapter. The build and audit passed with 428 declarations.

## Controller timeouts and post-reply handling

`cmd-usb.log`: 30 synthetic RV32 checks, including a busy command register, a command that
never completes, a disabled endpoint and a successful enable. `cmd-device.log`: the host
fixture checks that the first post-reply poll sees a wiped arena, then offers a second
request and checks that no byte is consumed. `cmd-adapter.log` is relocatable only. The
post-reply wait gives the host time to drain the signature before startup resets the board;
its duration and the CLI quiet interval are not validated on silicon.

## Earlier Unicorn timeout

`c2c88603e61ef4a39c666b568d2021d9a2d8a2fe`, flat SHA-256
`dc71266a99b8ce438f4e1115bcfda9c285aef25e8e91c48c8c7f04279d643ef8`, session 11886:
the last heartbeat was `l_LeanKey_Fast_keygenF: 1800.0s pc=0x10052`. The harness exited 1
with `timeout or invalid return`. No signature or stack watermark. The source excerpts in
the traceback came from a later version of `check.py` on disk, not a journal assertion.

## Torn target slot

`torn-rv.log` tests flat `a376b105e7c42ac1775d63729d2022278b5e7ced6b1ebad55ef7a496df1cfa48`.
`torn-device.log` includes a simulated torn pair at boot. `torn-adapter.log` is relocatable
only. `torn_write` assumes a valid start, room for a ticket and an unchanged non-target slot.
If the target is arbitrary after interruption, the device refuses incoherent pairs; otherwise
the recovered pair refines `Atomic`. This is not a guarantee of peer isolation, faithful
readback, durability, provisioning or rollback protection. The public fixture is unchanged.
The build and `scripts/axiom_audit.py --check` passed for 422 declarations.

## Full RV32 journal fixture

`df9fbc140bd0fe4a982cdd308b08d005f7822c3b`, `bash plugins/bao1x/offline/run.sh` then
`bash plugins/bao1x/offline/qemu.sh`: see `journal-qemu.log`. The Linux wrapper embedded
the unchanged flat image at `0x10000` and called `completeDemo` for seed `80..9f`,
message `a0..c3`, confirmed, slots `(339998,339999)` then `(340000,339999)`.
All 5646 bytes matched the pinned upstream vector and verified with `evm/sphincs.py`.
499 seconds is emulator wall time, not chip latency. No physical I/O or persistence.

SHA-256 (flat file and extracted `.image` compared byte for byte):

```text
1855f15b51b99f46203c336f8173dc797d4f03cf5ea41c069b997db4c50f0422  chain.elf
f3000602728e6bd78b94cf290f85ab037ab8170ad8bc373dbe8bc0255c02b1fd  chain.bin
0ac5c7bc7c16348662d893780302ee18d239469ed140d7e307b06cf8c6e76915  qemu.elf
f8c866256a10a90524fecdad9b67c5e6678a4ecaa18bf32f60ab18600907e0fd  qemu-riscv32
c4695ca32e892dea01f77d1535bed0482204c3f65590545935a49e7d98fbca85  qemu.sig
```

## Adapter and CDC

`bash plugins/bao1x/offline/device.sh` produced `device-e2e.log`: one exact fixture and eleven
silent negative cases, then the real CLI through a PTY with simulated peripherals and the
compiled signer. `usb.sh` produced `usb.log`: 26 compiled RV32 cases with synthetic controller
events. A 5646-byte reply used 12 transfers and 48 polls in this model. A 47-poll budget
failed even though all bytes had been submitted. No automatic retry is safe.

`adapter.sh` produced `adapter.log`. These section sizes are for a relocatable object, not
firmware. No persistent backend is linked. The Xous reference at `19bdc46729c7c8ebe8842d3573f9146632ad0a5a`
uses 32-byte alignment (`libs/bao1x-hal/src/rram.rs`); this is not evidence that a 32-byte
write is power-fail atomic. USB port change and descriptor handling were checked against
`libs/bao1x-hal/src/usb/driver.rs`. No physical board writes or boot tests were performed.

## Two-slot readback and address refinement

`turbo-lean --max-memory-mb 4096 build --project-dir .` and the audit passed 412 declarations.
Upstream heads still match the three pins below. The unmodified ABI and checked helpers
with forced inlining produced the RV32 image `f3000602728e6bd78b94cf290f85ab037ab8170ad8bc373dbe8bc0255c02b1fd`.
Text plus constants: 57618 bytes. Largest static frame: 432 bytes. `journal-rv32.log` is
the default short emulator suite, not a full signing result. `journal-host.log` exercises
the simulated two-slot commit in `completeDemo` plus ten arm64 signatures. The journal
assumes a serialized writer, atomic old-or-new slot writes, faithful reads and no rollback.
It does not assign physical addresses, provision a key or prove crash safety of ReRAM.

The earlier `linkedrv.log` run at `c6a6252267de29c511af40ac5a0255e2629aa1d4` used flat SHA-256
`3bf31490e99091c20e4839508d9460b368abe77ef5d128959e3cb0326309be8a` (file rehashed).
Session 38751 vanished after the chain checks. Session 24690 (`fullrv.log`, 14782 text bytes)
also vanished without a terminal result. Its overwritten binary has no recoverable digest.
Neither log contains a keygen or signature result. Neither run counts as a pass or timeout.

## One-shot signer boundary

`finish-host.log` and `finish-rv32.log` record `bash plugins/bao1x/offline/run.sh` followed
by `bash plugins/bao1x/offline/host.sh`. RV32 flat image SHA-256:
`dc71266a99b8ce438f4e1115bcfda9c285aef25e8e91c48c8c7f04279d643ef8`.
The host simulated ticket 340000, got the exact fixture and rejected an alternate message.
RV32 rejected six uncommitted or invalid requests with silence and no stale arena data.
The project build and 393-declaration audit passed. `finish_release` connects output to
`signF (keygenF s)`, not yet to `Protocol.answer`. Matching readback is not a storage
implementation: reusing the same inputs can repeat the call. The platform must prevent this.

## Fixed-message admission and serial client

`demo-rv32.log`: building with `LeanKey/Fast/Demo.lean` increased the offline ELF to
66434 bytes of text and constants. Flat image SHA-256:
`6c1f6aa69ce34c789760a781a3f16ba7fadf43288a7de6e6831283afd9c05e0b`.
All 9180 changes to one byte of the fixture and 75 combinations of length, button and
counter were checked in RV32 emulation. The 388-declaration audit passed. The fixture
is a public constant, not a way to confirm arbitrary messages on a displayless board.
The Dabao v3c BOM at `f1957a9f21be79f1a6c26d6807d0411eed38d357` lists two switches and
no display. The connected board's exact PCB revision is not established.

`python3 -B scripts/test_device_sign.py -v`: seven pseudo-terminal tests passed, including
fragmentation, stale input, wrong key, changed message, corrupted signature and deadline.
No device access. The received length and confirmation edge remain platform obligations.

## Fixed-buffer signer, after Q1

Upstreams fetched again: same `f074aa8c`, `b393177b`, `559cef17` as pinned below.
The built turbo-lean and Lean 4.36.0 passed the project build and 384-declaration audit,
including `keygenF`, `signF` and `sealReply`. The proof for `copy` requires nonoverlap
or a destination no higher than its source. `hashWork_keccak` and `shakeAt_spec` require
valid windows outside the first 400 bytes. Neither establishes that every caller meets them.

See `plugins/bao1x/offline/README.md`. LLVM 18 linked and internalized the Lean modules
and checked shims before optimization. On arm64, keygen plus five signatures took 0.812 s
and 0.810 s for the two test keys, excluding Python verification. The RV32 flat binary
SHA-256 was `3bf31490e99091c20e4839508d9460b368abe77ef5d128959e3cb0326309be8a`.
ELF text plus constants: 66302 bytes, external arena: 65536, largest static frame: 336.
No unresolved symbols or final relocations. Host and emulator logs: `fixed-host.log`,
`fixed-rv32.log`. Neither result is a silicon execution or a firmware policy test.

## Earlier probes

* Lean 4.36.0 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Linux arm64.
* `ethereum/lean-sphincs` `f074aa8c807d3bab6230e79014761469d35a54ca`: the scheme diff from
  `86b9b9b` changes documentation only. The Python oracle now checks inputs and bounds all four
  searches. `python3 scripts/oracle_boundaries.py -v` passed five tests with reduced search budgets
  and controlled digest/digit inputs. These are oracle tests, not device tests.
* `lake build scheme-kat`, then `python3 scripts/scheme_kat.py --dir ../kat --bin .lake/build/bin/scheme-kat`
  produced `kat.json` and `kat.log` with the corresponding `--json` and `--log` options.
* `Th0rgal/lean-native` `b393177b82659de01014e83f2f5b37c35ff841f2` built with `lake build lean-native`.
  `bash plugins/bao1x/offline/run.sh` produced `rv32-chain.log`, 9608 bytes of ELF text,
  SHA256 `f6a0ed30ec879fef8f2b583db56a307d233484c6680fcdf500eaf170d8f3782e` for `chain.elf`.
  This is offline emulation with four checked C shims, not a boot image.
* `Th0rgal/turbo-lean` fetched `559cef172c5256bbdd336cab11c71f15864c9250`. The local bootstrap
  used installed `turbo-lean 0.1.0`, not a verified build of that revision. `turbo-lean --max-memory-mb 4096 build --project-dir .`
  and `python3 scripts/axiom_audit.py --check` passed. The audit now includes dotted and attributed theorem names.
* Passive USB evidence: `1d50:6196`, Baochip-1x, bcdDevice 1.01, CDC ACM and `Bao Semi USB update vdisk`,
  128 MiB synthetic disk, `BAOCHIP` FAT volume. No mount, serial writes or firmware uploads in this probe.
  The descriptors match `betrusted-io/xous-core` `19bdc46729c7c8ebe8842d3573f9146632ad0a5a`,
  `bao1x-boot/boot1/src/platform/bao1x/usb/{mod,handlers}.rs`. This does not identify a board revision.
  Both stock UF2 routes program persistent storage. Do not copy an image as a RAM test.

## Clean replay of `fa1f009675d005b59f723113d1a7a3624238b983`

Built turbo-lean from `559cef172c5256bbdd336cab11c71f15864c9250` with `cargo build --locked --release`.
With its `target/release` and Lean 4.36.0 `bin` first on PATH in a fresh checkout:

```text
$ turbo-lean --version
turbo-lean 0.1.0 (559cef17)
$ turbo-lean --max-memory-mb 4096 build --project-dir .
[turbo-lean] BUILT & CACHED replay (271 artifacts, interface_hash=0e6b8bef7687.., 23421 ms)
$ python3 scripts/axiom_audit.py --check
axiom audit: 365 theorems, axioms within {Quot.sound, propext}
```

Local executable SHA256:

```text
7c94a4346c1d250e442b2afa7e4d9dd1bb9698dd9fee449629ddac92be7c57a8  turbo-lean
d1a299490ac7d1011355736b6ff800e407573d8530638e96b04fdd67843e3024  lean-native
```
