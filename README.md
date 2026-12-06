# LeanKey

A freestanding Lean 4 hardware signer for parameterized `leanSPHINCS` (`SPHINCS-`) targeting the open-source Baochip-1x (`Dabao`, RV32IMAC + silicon `Keccak-f[1600]` `combohash` + 4x 700 MHz `BIO` PicoRV32 cores).

Target codegen, silicon offloads, the freestanding C99/RV32 HAL, and SystemVerilog RTL proofs are isolated in a self-contained `lean-native` target plugin (`plugins/bao1x/`), keeping `Th0rgal/turbo-lean` target-agnostic and zero-fork. There is no Rust in the repository.

## What to read

| File | What it is |
| --- | --- |
| [`Spec.lean`](Spec.lean) | Top-level Lean 4 specification: parameterized signature sizes, §14 RRAM cache footprints, WOTS+C digit-sum validity, `WalletStepSpec` (`counter_monotone_and_bounded`), and `DisplayNonAmbiguousOn`. |
| [`LeanKey/Params.lean`](LeanKey/Params.lean) | Parameterized `leanSPHINCS` configurations (`leanSphincs-s`, `leanSphincs-f`, `leanSphincs`, Light 16 KiB and Standard 1 MiB RRAM subtree caches), ready for final Ethereum Foundation parameters. |
| [`LeanKey/BootSelfTest.lean`](LeanKey/BootSelfTest.lean) | Freestanding Lean 4 on-device kernel (`Keccak-f[1600](0)` verifier and 64-chain base-4 WOTS+C sum checker) compiled to RV32IMAC via `lean-native`. |
| [`PLAN.md`](PLAN.md) | Campaign plan: `plugins/bao1x/` (`LNTP v1`) refactoring, minimal signer scope, mutant backtesting (`M1..M5`), 3-model quorum gates (`Fable` + `Astra` + `Carbon`), and subagent wave DAG. |
| [`AGENTS.md`](AGENTS.md) | Architectural charter, Summit specification criteria, style rules, local toolchain paths, and `KAX62A` hardware lock protocol. |
| [`docs/SILICON_BRINGUP.md`](docs/SILICON_BRINGUP.md) | Dabao `KAX62A` factory audit receipt, zero-Rust `Ed25519ph` UF2 signing, `boot1` developer-mode bring-up, and pure Lean 4 compilation boundary. |

## Human Spec Card (Current Baseline, Pre-Wave 1)

**Sources.** `Spec.lean`, `LeanKey/Params.lean`, `LeanKey/BootSelfTest.lean`, `hw/`, and `scripts/` at `Th0rgal/leankey@main`.

**Kernel-checked (`0 sorryAx`).** `leanSphincsS_sigBytes` (`4,164 B`), `leanSphincsF_sigBytes` (`4,660 B`), `leanSphincs_sigBytes` (`5,684 B`), `leanSphincsS_light_cache_fits_16KiB` (`1,024` nodes, `16,384 B`), `leanSphincsS_standard_cache_fits_1MiB` (`65,535` nodes, `1,048,560 B`), and `counter_monotone_and_bounded` under `WalletStepSpec` (addressing the `nconsigny/SPHINCS-` §14 gap where software/on-chain verifiers do not enforce per-key signature lifetimes).

**Silicon-checked on Dabao `KAX62A`.** Pre-flash factory state captured in [`receipts/factory-state.txt`](receipts/factory-state.txt) (`boot1 v0.10.0-61-g5397e1b48`, CM7 and debug fused off). First zero-Rust `Ed25519ph`-signed freestanding RV32IMAC `.uf2` (`6,000 B`, `0` heap symbols) verified by silicon `audit` (`Next stage: key 3/3 (dev ) -> 60060000`, `Erase proof: erased`, `== IN DEVELOPER MODE ==`).

## What is not part of the claim yet

- Full `leanSPHINCS` keygen/signing (`Keccak.lean`, `WotsC.lean`, `Fors.lean`, `Xmss.lean`, `Wallet.lean`), `plugins/bao1x/` (`LNTP v1`), hands-free Corigine xUDC USB re-enumeration on `KAX62A`, and SymbiYosys RTL harnesses (`bio_bdma.sv`, `combohasha.sv`, `scedma_ac.sv`) are scheduled across Waves 0 to 3 in [`PLAN.md`](PLAN.md).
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
