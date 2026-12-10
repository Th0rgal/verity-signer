# LeanKey

LeanKey targets the standard profile of ethereum/lean-sphincs on the Baochip-1x Dabao. The signer accepts a 36-byte message and emits a 5,646-byte signature. The repository contains the Lean port of the scheme (matching the pinned upstream vectors byte for byte), its contract and proofs, and the board bring-up of an earlier design.

## What to read

| File | Purpose |
| --- | --- |
| [PLAN.md](PLAN.md) | Pinned upstream design, migration steps and acceptance gates |
| [AGENTS.md](AGENTS.md) | Target constraints, review process and hardware access |
| [Silicon bring-up](docs/SILICON_BRINGUP.md) | Factory audit and signed boot image |
| [Spec.lean](Spec.lean), [Spec/](Spec) | The contract of the signer, wallet and emission |
| [Q1 dossier](receipts/quorum/gate-Q1-dossier.md) | Clauses, mutants, limits and review history |

## Human Spec Card

**Sources.** `LeanKey/`, `Spec.lean`, `Spec/`, `Tests/` at `Th0rgal/leankey@main`. Details and
pins are in the Q1 dossier.

**Kernel-checked (180 theorems, axioms within `propext` and `Quot.sound`).**
- `verify_sign`: every signature `sign` returns under a `keygen` key verifies under its public key.
- `walletStep_spec`, `life_spec`, `lifecycle_spec`: a signature needs a provisioned wallet, the
  user's approval of the exact signed bytes, and budget left. It carries the next counter value
  and consumes exactly one unit. Resets after a reservation consume it. Over a whole life the
  counters strictly increase and never pass the limit (340,000 for the standard profile).
- `emission_spec`, `trace_leakable`: only the device's public key, signatures of its key on
  approved bytes, counter values, status codes and the self-test flag leave the device. The frames
  do not depend on the seed or scratch.
- `address_spec`, `mapping_spec`, `shown_faithful`, `intentStep_spec`: the address layout, the
  36-byte intent mapping, and a display that determines the intent.

**Host-checked.** The port reproduces the pinned public key and signature byte for byte (31 of 31),
and upstream `evm/sphincs.py` agrees.

**Silicon-checked on Dabao `KAX62A` (earlier design).** The pre-flash factory state is in
[`receipts/factory-state.txt`](receipts/factory-state.txt). A freestanding RV32IMAC `.uf2`, signed
with `Ed25519ph` and built from `LeanKey/BootSelfTest.lean`, was verified by the silicon `audit`.
The new signer has not run on the board yet.

## What is not part of the claim yet

- Lowering the port to the chip heap-free (Q2), device vectors and the persistent counter on the board (Q3), and the final report (Q4) are open gates in [PLAN.md](PLAN.md).
- The refinement from firmware to the device model, rollback of the flash store, physical side channels and glitch resistance are trusted or out of scope, as listed in the Q1 dossier.

## Checks

```bash
# 1. Kernel-check Lean 4 specifications and proofs (0 sorryAx)
TURBO_LEAN_HOME=/home/thomas/.cache/turbo-lean turbo-lean --max-memory-mb 6144 build --project-dir .

# 2. Axiom gate over every spec and mutant theorem
python3 scripts/axiom_audit.py --check

# 3. Build freestanding RV32IMAC ELF and signed Baochip-1x UF2 (0 Rust, 0 heap symbols)
./scripts/build_rv32.sh
```
