# LeanKey

Formally verified, zero-Rust, zero-OS **leanSPHINCS** hardware wallet running bare-metal Lean 4 on the open-source **Baochip-1x** (`RV32IMAC` + `Keccak-f[1600]` SCE + 4x 700 MHz `BIO` PicoRV32 cores), proven down to the open SystemVerilog RTL.

Built by **Verity Labs** for the **Dabao Open Hardware Hackathon** (Dec 2026).

## Architecture Overview

| Layer | Target / Component | Verification & Compilation |
| --- | --- | --- |
| **1. Protocol & Wallet Spec** | `leanSphincs-s` (`4,164 B`, ~39K EVM verify gas) & `leanSphincs-layered` (`EthLib` PR #152), wallet invariants | Pure Lean 4 (`Spec.lean`, `Proofs/`), `0 sorryAx`, `propext` + `Quot.sound` only |
| **2. Bare-Metal Signer** | Baochip-1x `baremetal` UF2 partition (VexRiscv `RV32IMAC`, 2 MiB SRAM, 4 MiB on-chip RRAM) | `turbo-lean` (`lean-native` freestanding linear-buffer backend — zero Rust, zero Xous OS, zero heap) |
| **3. Silicon Co-Design & RTL** | `combohasha.sv` (`HF_SHA3` raw 24-round `Keccak-f[1600]`), `bio_bdma.sv` (`picorv32.v` WOTS+C grinding), `scedma_ac.sv` | `LNIR -> RV32` verified emitter + SymbiYosys / Bitwuzla + Verilator RVFI equivalence (`bao-lean-rtl` methodology) |
| **4. Physical Assurance** | PQ-hardened `boot0`/`boot1` (`SLH-DSA-SHA2-128-24`), RRAM one-way counters, glitch/mesh sensors, WLCSP die | Hardware monotonic signature-budget counter + optical die inspection via **IRIS** |
| **5. Ethereum Integration** | `nconsigny/SPHINCS-` (`LeanSphincs-SAsm.sol` / `LeanSphincs-LayeredAsm.sol`) | Live ERC-4337 (`SphincsAccount` on Sepolia) & EIP-8141 Frame Tx (`SphincsFrameAccount`) |

## Explicit Trust Boundary

- **Proved in Lean 4:** `leanSPHINCS` keygen/signing functional correctness (KAT-equivalent to `nconsigny/SPHINCS-` & `EthLib`), `Secret` capability non-leakage, crash-atomic monotonic signature-budget counter, injective transaction confirmation display (`txHash tx != txHash tx' -> display tx != display tx'`), and `LNIR -> RV32` BIO microkernel refinement.
- **Checked against Open RTL (SymbiYosys / Bitwuzla / Verilator):** Equivalence of `combohasha.sv` / `hashcore.sv` (`HF_SHA3`) to the Lean `Keccak-f[1600]` specification, BIO `picorv32.v` WOTS+C retirement trace equivalence, and `scedma_ac.sv` key-slot access control.
- **Trusted / Physical Scope:** `turbo-lean` freestanding RV32IMAC lowering (differential-tested on hardware), Yosys/Bitwuzla solver soundness, factory `boot0`/`boot1` (`SLH-DSA-SHA2-128-24` + Ed25519ph; opt-in mandatory PQ via one-way counter), and probabilistic optical die assurance via IRIS (not a deductive proof of wafer fabrication).
