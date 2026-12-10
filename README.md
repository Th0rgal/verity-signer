# LeanKey

LeanKey targets the standard profile of ethereum/lean-sphincs on the Baochip-1x Dabao. The planned signer accepts a 36-byte message and emits a 5,646-byte signature. The repository currently contains board bring-up and contracts for an earlier signing scheme.

## What to read

| File | Purpose |
| --- | --- |
| [PLAN.md](PLAN.md) | Pinned upstream design, migration steps and acceptance gates |
| [AGENTS.md](AGENTS.md) | Target constraints, review process and hardware access |
| [Silicon bring-up](docs/SILICON_BRINGUP.md) | Factory audit and signed boot image |
| [Spec.lean](Spec.lean) and [parameters](LeanKey/Params.lean) | Previous scheme contracts awaiting migration |

## Human Spec Card (Legacy Wave 0 and Board Evidence)

**Sources.** `Spec.lean`, `LeanKey/Params.lean`, `LeanKey/BootSelfTest.lean`, `hw/`, and `scripts/` at `Th0rgal/leankey@main`.

**Kernel-checked (`0 sorryAx`).** `leanSphincsS_sigBytes` (`4,164 B`), `leanSphincsF_sigBytes` (`4,660 B`), `leanSphincs_sigBytes` (`5,684 B`), `leanSphincsS_light_cache_fits_16KiB` (`1,024` nodes, `16,384 B`), `leanSphincsS_standard_cache_fits_1MiB` (`65,535` nodes, `1,048,560 B`), and `counter_monotone_and_bounded` under `WalletStepSpec` (addressing the `nconsigny/SPHINCS-` §14 gap where software/on-chain verifiers do not enforce per-key signature lifetimes).

**Silicon-checked on Dabao `KAX62A`.** Pre-flash factory state captured in [`receipts/factory-state.txt`](receipts/factory-state.txt) (`boot1 v0.10.0-61-g5397e1b48`, CM7 and debug fused off). First zero-Rust `Ed25519ph`-signed freestanding RV32IMAC `.uf2` (`6,000 B`, `0` heap symbols) verified by silicon `audit` (`Next stage: key 3/3 (dev ) -> 60060000`, `Erase proof: erased`, `== IN DEVELOPER MODE ==`).

## What is not part of the claim yet

- Upstream-compatible signing, host and device vector matches, the operational target plugin, and accelerator proofs are open gates in [PLAN.md](PLAN.md).
- `lean-native` extraction to `LNIR_WIRE_V1`, `clang`/`ld.lld` linking, physical power/EM side channels, and glitch resistance outside the modeled monotonic counter step are trusted or out of scope unless explicitly discharged in `receipts/rtl/`.

## Checks

```bash
# 1. Kernel-check Lean 4 specifications and proofs (0 sorryAx)
TURBO_LEAN_HOME=/home/thomas/.cache/turbo-lean turbo-lean --max-memory-mb 6144 build --project-dir .

# 2. Inspect public Human Spec Card and syntactic spec hygiene
TURBO_LEAN_HOME=/home/thomas/.cache/turbo-lean turbo-lean spec-card --public-only Spec.lean
TURBO_LEAN_HOME=/home/thomas/.cache/turbo-lean turbo-lean audit-spec Spec.lean

# 3. Build freestanding RV32IMAC ELF and signed Baochip-1x UF2 (0 Rust, 0 heap symbols)
./scripts/build_rv32.sh
```
