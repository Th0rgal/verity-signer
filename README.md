# LeanKey

Formally verified, zero-Rust, zero-OS **leanSPHINCS** hardware wallet targeting the open-source **Baochip-1x / Dabao** (`RV32IMAC` + silicon `Keccak-f[1600]` SCE + 4x 700 MHz `BIO` PicoRV32 cores), with proofs down to the open SystemVerilog RTL.

Built by **Verity Labs** for the **Dabao Open Hardware Hackathon** (Dec 2026).

- **Bring-up & Pure Lean 4 Compilation Report:** [`docs/SILICON_BRINGUP.md`](docs/SILICON_BRINGUP.md)
- **Pre-flash Factory Hardware Receipt (`KAX62A`):** [`receipts/factory-state.txt`](receipts/factory-state.txt)

---

## Repository Structure

| Path | Description |
| --- | --- |
| [`LeanKey/Params.lean`](LeanKey/Params.lean) | Parameterized `leanSPHINCS` configuration (`leanSphincs-s`, `leanSphincs-f`, `leanSphincs`, Light 16 KiB & Standard 1 MiB on-chip RRAM cache plans) ready to swap in final EF parameters |
| [`Spec.lean`](Spec.lean) | Top-level Lean 4 specification: wire-size & §14 RRAM cache-node theorems, WOTS+C digit-sum predicate, `WalletStepSpec`, proved `counter_monotone_and_bounded` (`0 sorryAx`), and `DisplayNonAmbiguousOn` |
| [`LeanKey/BootSelfTest.lean`](LeanKey/BootSelfTest.lean) | Pure freestanding Lean 4 on-device kernel (`Keccak-f[1600](0)` verifier + 64-chain base-4 WOTS+C sum checker), compiled to `RV32IMAC` via `lean-native` |
| [`hw/`](hw/) | Zero-Rust bare-metal hardware layer (`link.ld` @ `0x60060300`, `crt0.S`, freestanding C99 Corigine xUDC USB 2.0 HS CDC-ACM `usb_cdc.c`, and `combohash` `HF_SHA3` MMIO `mmio.c`) |
| [`scripts/baosign_uf2.py`](scripts/baosign_uf2.py) | Zero-Rust Python stdlib `Bao1xV1` `SignatureInFlash` (`Ed25519ph` `dev.key`) signer & `0xa7d76373` UF2 packer |
| [`scripts/uf2_flash.py`](scripts/uf2_flash.py) | `boot1` USB-serial base64 UF2 uploader & post-flash `audit` verifier |
| [`scripts/build_rv32.sh`](scripts/build_rv32.sh) | Reproducible Lean 4 -> `lean-native` 32-bit LLVM IR -> `clang`/`ld.lld` `RV32IMAC` ELF -> fail-closed `0`-heap check -> signed `.uf2` |

## Build & Verify

```bash
# 1. Kernel-check Lean 4 specifications & proofs (0 sorryAx)
TURBO_LEAN_HOME=~/.cache/turbo-lean turbo-lean build --project-dir .

# 2. Build freestanding RV32IMAC ELF + signed Baochip-1x UF2 (0 Rust, 0 heap symbols)
./scripts/build_rv32.sh
```

## Explicit Trust Boundary

- **Proved in Lean 4 (`Spec.lean`):** Parameterized signature wire sizes, §14 RRAM cache footprints, and hardware signature-budget monotonicity (`counter_monotone_and_bounded` — addressing the `nconsigny/SPHINCS-` §14 gap where software/on-chain verifiers cannot enforce per-key signature lifetimes).
- **Verified on Dabao `KAX62A` Silicon (`docs/SILICON_BRINGUP.md`):** Factory state audit, zero-Rust `Ed25519ph` `SignatureInFlash` validation by `boot1` (`Next stage: key 3/3 (dev ) -> 60060000`), and `Erase proof: erased` developer-mode transition.
- **In Progress (Next Milestones):** Corigine xUDC bare-metal re-enumeration bring-up on `KAX62A`, full freestanding Lean 4 `leanSphincs-s` signing pipeline over silicon `combohash`, `LNIR -> RV32` BIO WOTS+C grinder + SymbiYosys RTL proofs (`combohasha.sv`, `bio_bdma.sv`), and first-class `riscv32imac` target integration in `Th0rgal/turbo-lean` (`lean-native`).
