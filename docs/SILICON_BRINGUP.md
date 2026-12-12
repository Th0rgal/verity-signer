# LeanKey: Silicon Bring-Up & Pure Lean 4 Compilation Architecture

## 1. Current Pure Lean 4 vs. Bare-Metal Compilation Status

### Did we modify `Th0rgal/turbo-lean` (`lean-native`) yet?
**No. `Th0rgal/turbo-lean` is currently unmodified (zero-fork discipline).**

Today, `lean-native v0.5.0` (as installed on `m2air` at `/nix/store/...-turbo-lean-0.1.0-aee2d17/bin/lean-native`) natively supports `x86_64`, `arm64`, `wasm32`, `nvptx64`, and `apple_metal` in `compile-llvm`, and does **not** yet have a named `--arch riscv32imac` CLI flag on `main` (the freestanding `riscv32imac` linear-buffer backend used in `Th0rgal/lean-ledger-bitcoin` lives on `turbo-lean` branch `feat/freestanding-linear-buffers`).

To run pure Lean 4 on Baochip-1x (`RV32IMAC`) immediately without waiting on a `turbo-lean` rebuild:
1. **`lean-native compile-llvm --arch wasm32`** emits pointer-width-32 (`ILP32`), zero-runtime, zero-allocation LLVM 18 IR directly from pure Lean 4 (`LeanKey/BootSelfTest.lean`).
2. **`scripts/build_rv32.sh`** rewrites the two target header lines (`target datalayout = "e-m:e-p:32:32-i64:64-n32-S128"` and `target triple = "riscv32-unknown-none-elf"`) and compiles the IR with **LLVM 21 `clang -march=rv32imac -mabi=ilp32 -Oz -ffreestanding`** + **`ld.lld`**.
3. **Fail-closed ELF symbol gate:** `scripts/build_rv32.sh` inspects the linked ELF with `llvm-nm` and fails closed if any `malloc`, `free`, or `lean_alloc_*` runtime symbol is present.

Example of the exact RV32IMAC machine code emitted from `LeanKey/BootSelfTest.lean` (`verifyKeccakZeroLane0`) at `0x60060480`:
```asm
60060480 <leankey_verify_keccak_zero_lane0>:
  lui   a2, 0x40e1e
  addi  a2, a2, -0x219      # 0x40E1DDE7 (FIPS 202 Keccak-f[1600](0) lane 0 lo32)
  xor   a0, a0, a2
  lui   a2, 0xf1259
  addi  a2, a2, -0x87       # 0xF1258F79 (FIPS 202 Keccak-f[1600](0) lane 0 hi32)
  xor   a1, a1, a2
  or    a0, a0, a1
  seqz  a0, a0
  ret
```

### What is Pure Lean 4 vs. Freestanding C99 / RV32 Assembly Today

| Component | File | Language | Role |
| --- | --- | --- | --- |
| Parameterized `leanSPHINCS` family config | `LeanKey/Params.lean` | **Pure Lean 4** | Parametric `(n, h, d, a, k, w, l, swn, keptSubtreeHeight, cacheMinLevel, maxSignatureBudget, tweakLayout)` for `leanSphincs-s`, `-f`, `leanSphincs`, and future final EF params |
| Top-level formal specification & proofs | `Spec.lean` | **Pure Lean 4** | Kernel-checked wire sizes (`4,164 B` / `4,660 B` / `5,684 B`), §14 RRAM cache-node footprints (`1,024` / `65,535` nodes), `WalletStepSpec`, and proved `counter_monotone_and_bounded` (`0 sorryAx`) |
| On-device `Keccak-f[1600]` & WOTS+C kernel | `LeanKey/BootSelfTest.lean` | **Pure Lean 4 → RV32IMAC** | Compiled via `lean-native` to freestanding RV32IMAC machine code (`leankey_verify_keccak_zero_lane0`, `leankey_base4_sum_u32`, `leankey_wots_sum64_check`) |
| Reset vector & trap fail-safe | `hw/crt0.S` | **RV32IMAC Assembly** | Sets stack in 2 MiB SRAM (`0x611ffff0`), installs `mtvec` fail-safe reset, copies `.data`, zeroes `.bss`, jumps to `leankey_hw_entry` |
| Peripheral MMIO & Corigine xUDC USB CDC | `plugins/bao1x/hal/usb_cdc.c`, `hw/mmio.c` | **Freestanding C99 (`0` Rust)** | Polling Corigine xUDC USB 2.0 HS CDC-ACM driver (`0x50202000`), Dabao `PC13` `SE0`/button IOX (`0x5012F000`), and `combohash` `HF_SHA3` DMA (`0x4002b000`) |
| Image signing & UF2 flashing | `scripts/baosign_uf2.py`, `scripts/uf2_flash.py` | **Python 3 (stdlib only)** | Zero-Rust RFC 8032 `Ed25519ph` `SignatureInFlash` signer (`768 B` header at `0x60060000`) and `0xa7d76373` UF2 packer/uploader |

### Planned Upstream Addition to `Th0rgal/turbo-lean` (`lean-native`)
To eliminate both the `--arch wasm32` datalayout sed step and the C99 MMIO glue for the cryptographic core:
1. Port `feat/freestanding-linear-buffers` (`riscv32imac-unknown-none-elf` target + linear mutable `ByteSlice`/`WordSlice` buffers) onto `turbo-lean` `main` so `lean-native` natively emits freestanding `RV32IMAC` objects with zero IR post-processing.
2. Add a **Baochip-1x BIO `RV32I/RV32IMAC` direct machine-code emitter** (extending `Th0rgal/bao-lean-rtl`'s kernel-verified `LNIR -> RV32` emitter with bounded loops and BIO FIFO register intrinsics `x16..x31`) so the WOTS+C / FORS grinding microcode running on the four 700 MHz BIO cores bypasses LLVM/C completely and carries a Lean 4 + SymbiYosys RVFI proof down to `bio_bdma.sv`.

---

## 2. Dabao (`KAX62A`) Hardware Verification Log

1. **Pre-flash Factory Audit (`receipts/factory-state.txt`):**
   - Verified USB High-Speed enumeration (`1d50:6196`, serial `KAX62A`), `Stepping: A0`, `boot1` `v0.10.0-61-g5397e1b48` (`bao2-0`), `bootwait: Enable`, `CM7 & debug confirmed fused off`, `Possible attack attempts: 0`.
2. **Zero-Rust `Ed25519ph` Signature & Developer-Mode Transition:**
   - Uploaded our signed `baremetal` UF2 (`FunctionCode::Baremetal = 6`, `BAREMETAL_START = 0x60060000`) over `boot1` serial (`uf2 <base64>`).
   - Silicon `boot1` `audit` verified the signature and key slot: `Next stage: key 3/3 (dev ) -> 60060000`.
   - First `boot` executed `hardened_erase_policy`, wiping factory secrets (`Erase proof: erased`) and entering `== IN DEVELOPER MODE ==` (verified via post-replug `boot1` `audit`).
3. **Trap-Vector & Peripheral Clock Findings Fixed in `hw/crt0.S` & `hw/mmio.c`:**
   - On the first 27-block `usb_cdc.c` test (`8deab71`), `boot1` asserted `PC13` `SE0` low and jumped to `0x60060300`, where three bare-metal VexRiscv constraints were identified and fixed:
     1. **64-byte `mtvec` alignment (`.p2align 6`):** VexRiscv masks the lower bits of `mtvec`; aligning `_trap_reset` to 64 bytes prevents trap vectors from aliasing back into startup code.
     2. **Trap handler peripheral independence:** `_trap_reset` now writes `0x55AA` directly to `SFR_RCURST0` (`0x40040080`) in 4 instructions without touching Corigine xUDC (`0x50202000`), avoiding double-faults if the USB clock is gated.
     3. **No optional `Zicntr` `mcycle` CSR:** Baochip-1x's VexRiscv omits `mcycle` (raising illegal-instruction on `csrr mcycle`); `hw/mmio.c` now tracks hardware polling counts directly (to be paired with `d11ctime` MMIO millisecond ticks).
