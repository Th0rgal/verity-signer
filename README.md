# LeanKey

LeanKey targets the standard profile of ethereum/lean-sphincs on the Baochip-1x Dabao. The physical KAX62A ran Lean-generated RV32 `signF` on a fixed public 36-byte test message. The [5,646-byte capture and independent Python verification](receipts/silicon/README.md) match. This benchmark uses a precomputed test tree and does not exercise user confirmation, the persistent budget or an end-to-end machine proof.

## KAX62A public demo

On the already provisioned DGX Spark board in boot1 recovery, with Linux CDC access
across re-enumeration, PyNaCl and the pinned Python reference available, run:

```sh
python3 scripts/live_demo.py --output demo.sig
```

Wait for the prompt, then press and release **SW2** once. There is no trusted
display. The only accepted message is the 36 bytes `a0` through `c3` inclusive.
USB disconnects during signing. The host checks the returning device on the same
port and verifies the signature with `evm/sphincs.py` before creating a new file.
Never retry automatically: a lost response may have consumed a ticket.

```text
Host D + message -> Lean message check -> SW2 / USB disconnect
  -> OneWayCounter + ReRAM journal readback -> Lean signF with SCE
  -> USB reconnect -> host G -> 5,646 bytes -> Python verification
```

This is a public test key. [Silicon evidence](receipts/silicon/README.md) covers
provisioning, reset, refusal and cancellation. The SW2-authorized round trip is
pending. The RV32 proofs below target a different, software-only ELF.

## What to read

| File | Purpose |
| --- | --- |
| [PLAN.md](PLAN.md) | Pinned upstream design, migration steps and acceptance gates |
| [Verification roadmap](docs/VERIFICATION_ROADMAP.md) | Checked connections, exact executable evidence and remaining trust |
| [AGENTS.md](AGENTS.md) | Target constraints, review process and hardware access |
| [Silicon bring-up](docs/SILICON_BRINGUP.md) | Factory audit and signed boot image |
| [Protocol](Spec/Protocol.lean), [framing](Spec/Framing.lean) | Firmware refinement targets |
| [Signer refinement](Spec/Fast/Sign.lean), [layers](Spec/Fast/Layers.lean) | Fixed-buffer signer and journal-gated reply against the local Lean scheme |
| [Upstream bridge](verification/UpstreamDevice.lean), [arena policy](verification/Arena.lean) | Exact upstream keygen and signing result, authorization and every final arena byte |
| [Trace](verification/UpstreamTrace.lean) | Final arena snapshots across visits, including skipped calls and malformed requests |
| [RV32 dispatch](verification/RV32Dispatch.lean), [Sail checks](receipts/sail/README.md) | Linked journal helpers, counter checks, selected ISA comparisons and remaining assumptions |
| [Linked decision](verification/RV32Decision.lean) | From `completeDemo` entry to the linked `keygenF` entry or refusal return, for all initial counter pairs |
| [Keygen prefix](verification/RV32AddressEntry.lean), [address](verification/RV32Address.lean), [sponge entry](verification/RV32KeygenSponge.lean) | Through the first sponge call, including the tree bound, domain bytes, seed copy and packed region arguments. |
| [First block](verification/RV32FirstBlock.lean), [lane clear](verification/RV32SpongeClear.lean) | From `completeDemo` to the refusal return or the first `xorLanes` entry with the exact arena and padding arguments. |
| [First lane](verification/RV32LaneDispatch.lean), [state read](verification/RV32StateRead.lean) | The authorized path loads all eight bytes of lane zero. The same linked read sequence recovers `Fast.ld` for arbitrary represented data and any lane 0 through 16. |
| [Sponge input](verification/RV32EightBytes.lean), [packing](verification/RV32PackValue.lean), [lane XOR](verification/RV32XorValue.lean) | The linked first-lane path computes `Fast.ld ^^^ Fast.lw` in two registers. |
| [Absorption loop](verification/RV32Loop.lean), [return](verification/RV32Absorbed.lean) | The modeled RV32 path absorbs all 17 lanes of the first keygen block and returns to the sponge with the exact arena. |
| [Permutation entry](verification/RV32RoundsEntry.lean), [guard](verification/RV32RoundBegin.lean), [first lane](verification/RV32RoundsLane.lean) | The linked first `roundsF` call establishes the round counter, checks the arena pointer and spills lane zero as two words matching `Fast.ld`. |
| [Permutation](verification/RV32Permutation.lean), [chi loop](verification/RV32ChiSweep.lean), [return](verification/RV32RoundsExit.lean) | The linked RV32 model computes all 24 Keccak rounds and returns the exact represented arena to the sponge. |
| [Squeeze](verification/RV32SqueezeLoop.lean), [frame and return](verification/RV32SpongeScope.lean) | The first keygen sponge writes 50 bytes at offsets 432 through 481 and returns with the stack pointer and 13 saved registers restored. |
| [Indexed leaf](verification/RV32LeafBody.lean), [WOTS seed expansion](verification/RV32LeafExpand.lean), [multi-block squeeze](verification/RV32SqueezeFull.lean) | Each leaf uses its own type-5 address and receives 648 bytes of WOTS seed material. |
| [WOTS entry](verification/RV32WotsEntry.lean), [input window](verification/RV32WotsWindow.lean), [chain loop](verification/RV32ChainLoop.lean) | The linked path selects public-key mode, copies all 18 bytes of chain zero and returns from all 15 domain-one hashes to the WOTS caller. |
| [WOTS copy-back](verification/RV32WotsBack.lean), [remaining chains](verification/RV32WotsComplete.lean) | For any represented input the public-key call runs all 36 chains and returns the exact `wotsChains` arena. This does not cover signing mode. |
| [Leaf hash](verification/RV32LeafDigest.lean), [full blocks](verification/RV32FullBlocks.lean) | The model absorbs 688 bytes, pads the final block and returns the 18-byte digest at the indexed destination. |
| [All leaves](verification/RV32LeavesAll.lean), [Merkle levels](verification/RV32LevelsAll.lean) | The linked RV32 path produces 1,024 public leaves in `[28648,47080)`, hashes 1,023 parents and copies the 18-byte tree root to offset 610. This precedes root extension. |
| [Root extension](verification/RV32ExtendAll.lean), [signer entry](verification/RV32SignerEntry.lean) | On authorization the linked model executes all of `keygenF`, checks its flag and enters `signF` with the exact keygen arena. This does not establish the entire calling convention or execute the signing body. |
| [Crypto returns](verification/RV32CryptoReturn.lean) | Separate return-site proofs for both flag checks, failure cleanup and success transfers, conditional on their input states. |
| [Linked release](verification/RV32Release.lean), [arena scrubber](verification/RV32Seal.lean) | From the signing return site through both cleanup paths and caller return. Assumes the signer's output and live frame, not that signing produced an authorized signature. |
| [Authorization](verification/RV32Authorized.lean), [refusal](verification/RV32Denied.lean) | Fixed demo only. Denied calls return the cleared arena with one error byte, preserving the caller ABI but leaving stack spills. |
| [Q1 dossier](receipts/quorum/gate-Q1-protocol.md) | Current scope, mutants, limits and review history |
| [Offline demo](plugins/bao1x/offline/README.md) | CLI, adapter, journal and USB replay without a board |

## Human Spec Card

**Sources.** [Protocol](LeanKey/Protocol.lean), [proofs](Spec/Protocol.lean),
[mutants](Tests/Protocol.lean), [pinned scheme](refs/lean-sphincs/formal/Scheme/Spec.lean).

**Boundary.** The seed and derived secrets are private. The host chooses complete packets,
not confirmation events. A trusted display and button must confirm the exact 36 bytes.
This is raw-message signing, not transaction review. No chain, amount or recipient is authenticated.
Only a successful signature is sent. FORS openings and WOTS values inside it are intentional.
Failure is observable as silence. This prototype assumes a fixed test key, a public verification
key supplied separately, and atomic, non-rollback storage of the charge before execution.

```text
host packet -> show bytes -> physical confirmation -> durable charge -> sign once -> signature
cancel/reset -> clear volatile authorization, retain charge
```

**Current implementation.** The offline adapter accepts only the published message `a0` through
`c3` and uses the public seed `80` through `9f`. A fresh button edge is not a trusted display.
It does not authorize arbitrary messages. The PTY test simulates the button and storage, while
the RV32 USB tests simulate controller events. There is no deployable signer image yet.

```text
device_sign.py -> CDC -> device.c -> Lean prepareDemo -> two-slot commit/readback
       |                       -> Lean completeDemo -> 5646 bytes or silence
       +-- verify with pinned evm/sphincs.py before writing stdout
```

**Kernel-checked (524 audited declarations, axioms within `propext` and `Quot.sound`).**
- `keyed_sign`: for any initial arena, the standard fixed-buffer signer after key generation
  returns exactly the local `LeanKey.sign` result for its seed and message, including failure.
  `layers_spec` covers both reconstructed trees, the retained top tree and all eight surrogates.
- `complete_spec` connects that result to the demo's journal admission check and sealed reply.
  `release_exact` proves every nonempty demo reply has length 5,646, equals the local scheme's
  signature on the fixed message and verifies under the public key for the loaded seed.
- `verify_sign`: every signature `sign` returns under a `keygen` key verifies under its public key.
- `confirmed_only`: every call immediately follows receipt and physical confirmation of those
  same bytes. `life_accounted`: tickets strictly increase up to 340,000. Reset cannot refund one.
- `signed_only`, `exact_replies`: from idle, every reply is a 5,646-byte signature for a
  received and physically confirmed message. Successful calls produce exactly the ordered replies.
- `authorized_only`: agreement on answers to calls in this trace suffices for identical observations,
  including silence. `lifetime_limit` counts attempted calls regardless of result. The earlier
  `Spec/Emission.lean` status-frame model is not the firmware contract.
- `exact_slots`: one observation per event, including silence, with no reordered or extra replies.
  This is about protocol events, not elapsed time. The older wallet and transaction examples
  are separate models and are not security guarantees for this prototype.
- `demo_call`: a nonzero proposed ticket for the fixed demo requires the 36 bytes `a0` through
  `c3`, a confirmation input of one and available budget. It corresponds to the abstract
  receive, confirm, execute trace. This does not prove a button was pressed or a ticket persisted.
- `finish_release`: a nonempty demo reply requires matching nonzero storage readback and
  contains the fast signer's signature slice. `rejects_stale_reply` rules out forwarding
  the old buffer on a missing commit. Fresh, atomic, non-replayable storage is still assumed.
- `release_commit` and `releases_strict`: the two-slot demo requires exact readback of both
  slots, and replies use strictly increasing tickets under serialized, durable, non-rollback
  commits. `torn_write` proves that if an interrupted write leaves the other slot intact,
  any accepted pair is the old or intended pair. No ReRAM driver is certified by this proof.
- `execution_bound` counts the enabled branches of `completeDemo` in a serialized log,
  regardless of their outcome. `dispatch` identifies the guard; `seed_frame` shows that
  writing only the seed preserves authorization. A cut before entry may waste a ticket.
  Faithful logging, one invocation per readback and compiled execution remain trusted.
- `address_spec`: the fixed-buffer hash input starts with the public seed and the reference
  22-byte address. The fast path uses a zero-extended 32-bit tree number.
- `wots_secrets` and `fors_secrets`: SHAKE expansion in the arena yields the reference
  secret blocks for each WOTS key and all 16 FORS columns, before chain or tree processing.
- `wots_counter_spec`: the WOTS signing entry point reaches the chain computation with
  the first reference counter and its 36 digits, or sets the failure flag on exhaustion.
  `chain_digit` relates the high/low nibble selection to each reference chain length.
- `wots_sign_spec` and `wots_pk_spec` compose all 36 chains, including seed expansion,
  slot updates, serialization and public-key compression. `wots_verified` proves that
  the reference verifier recovers the fast public key from a successful 652-byte result.
  These are Lean source proofs, not proofs of the binary.
- `tree_spec` proves the fast builder packs all reference WOTS leaves and parent
  rows and copies the exact root. `path_spec` reads that packed tree, proving the
  authentication bytes and preservation outside a disjoint, bounded destination.
- `fors_leaves` and `fors_parents` prove the in-place FORS row updates, including
  preservation of unread inputs. `fors_path` proves the sibling bytes and root
  for one column given its reference leaf row and address prefix. `fors_sign_spec` composes
  all 16 openings and the compressed root.
- `keygen_spec` proves standard key generation from the 32 seed bytes, including
  the kept tree, eight surrogates, final root, clear flag and unchanged message.
  `public_key` relates the two public fields to the reference 36-byte key.
  `keyed_selection` composes key generation with the randomizer search.
- `randomizer_spec`: given the stored standard key fields and a clear error flag, the
  fast signer selects the same first acceptable randomizer, leaf and FORS indices as
  `LeanKey.randomizer`, or fails after the same 2^32 attempts. This covers the initial
  Keccak hash, 144-bit carry and wraparound, not generation of the stored key fields.
- `digest_spec`: given the framed input, the fast Keccak call, 28-bit index and all 16
  FORS indices agree with the reference. `layer_positions` and `standard_cutoff` cover
  all three layers and the kept-leaf decision.

**Host-checked.** [31 native checks and 16 cross-checks](receipts/host/kat.log) passed.
The [fixed-buffer signer](LeanKey/Fast/Signer.lean) also passed ten independent signature
checks on arm64 from lean-native LLVM. [Offline RV32 checks](plugins/bao1x/offline/README.md)
cover the chain, runtime traps and arena cleanup. [QEMU RV32](receipts/host/torn-qemu.log)
also ran key generation and signing on the final simulated ticket. The signature matched the
upstream vector and passed Python verification. `sealReply_at` describes the arena after
cleanup, not stack erasure or authorization. Source refinement does not verify compilation.
No RTL result is claimed for this revision.

**Silicon-checked on Dabao `KAX62A` (earlier design).** The pre-flash factory state is in
[`receipts/factory-state.txt`](receipts/factory-state.txt). A freestanding RV32IMAC `.uf2`, signed
with `Ed25519ph` and built from `LeanKey/BootSelfTest.lean`, was verified by the silicon `audit`.
The new signer has not run on the board yet.

## What is not part of the claim yet

- Lowering the port to the chip heap-free (Q2), device vectors and the persistent counter on the board (Q3), and the final report (Q4) are open gates in [PLAN.md](PLAN.md).
- The refinement from firmware to the device model, rollback of the flash store, physical side channels and glitch resistance are trusted or out of scope, as listed in the Q1 dossier.
- Timing, power, EM, debug access, entropy, physical erasure, interrupted USB writes, the compiler,
  and real display and storage behavior are not proved. A packet is already delimited in the model.
  The upstream bridge fixes forward queries to Keccak-f. It does not transfer a random-permutation security bound to the hardware.

## Checks

For the mathematical bridge, put a clean `ethereum/lean-sphincs` checkout at
`../lean-sphincs` at the revision in `refs/lean-sphincs/PIN`. Run
`bash scripts/check_upstream.sh` with Lean 4.36.0. This separate check imports
the actual upstream scheme, not copied definitions. It does not test the board.

For the optional [upstream verifier proof](verification/UpstreamRelease.lean),
use a second clean checkout of `Th0rgal/lean-sphincs` at `../sphincs-constructive`,
revision `fea4f66742b3b7f4a73436d169e38093397ede3f` (upstream PR 100). Run
`bash scripts/check_upstream.sh --constructive-verifier` or append `--rv32`
for the fixture checks. This candidate replaces the last root comparison with
decidable equality. It is not the default pin or evidence of hardware execution.

For the [pinned RAM fixture](receipts/host/progress.md), first build the offline
adapter, then run `bash scripts/check_upstream.sh --rv32`. The check generates
`linkedDispatch` for bytes extracted from the ELF and audits its dependencies.
Run `python3 scripts/validate_rv32_ack.py` separately for byte mutations.
Do not install this fixture. It uses simulated storage.

The host client in `scripts/device_sign.py` sends one request with no retry. It checks the
pinned Python verifier and verifies the entire signature before output. Prefer `--output signature.bin`
for atomic publication at a new path in a trusted directory on a hard-link-capable filesystem.
It never overwrites an existing destination. This is not a power-loss durability guarantee.
Blocking stdout is supported, but a downstream failure can expose a prefix. Nonblocking
stdout is refused before requesting a ticket. Never automatically retry a failed publication. Run
`python3 scripts/test_device_sign.py -v` to test it on pseudo-terminals. The serial port must
be dedicated and already running signer firmware. **Do not send requests to the bootloader.**
Supply `--timeout` explicitly in seconds. Silicon latency has not been measured. The client
rejects immediately visible trailing data, not bytes delayed beyond its 100 ms
quiet window. A timeout does not imply the signing ticket is unused.

```bash
# 1. Kernel-check Lean 4 specifications and proofs (0 sorryAx)
TURBO_LEAN_HOME=/home/thomas/.cache/turbo-lean turbo-lean --max-memory-mb 6144 build --project-dir .

# 2. Axiom gate over every spec and mutant theorem
python3 scripts/axiom_audit.py --check

# 3. Build freestanding RV32IMAC ELF and signed Baochip-1x UF2 (0 Rust, 0 heap symbols)
./scripts/build_rv32.sh
```
