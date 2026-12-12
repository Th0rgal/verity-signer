#!/usr/bin/env bash
# build_rv32.sh: Zero-Rust Lean 4 -> LLVM IR -> RV32IMAC ELF -> Signed Baochip-1x UF2
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
BUILD_DIR="${REPO_ROOT}/build"
mkdir -p "${BUILD_DIR}"

LEAN_NATIVE="${LEAN_NATIVE:-/run/current-system/sw/bin/lean-native}"
CLANG="${CLANG:-$(ls -d /nix/store/*clang-21*/bin/clang | head -n 1)}"
LLD="${LLD:-$(ls -d /nix/store/*lld-21*/bin/ld.lld | head -n 1)}"
OBJCOPY="${OBJCOPY:-$(ls -d /nix/store/*llvm-21*/bin/llvm-objcopy | head -n 1)}"
NM="${NM:-$(ls -d /nix/store/*llvm-21*/bin/llvm-nm | head -n 1)}"

echo "[1/4] Emitting 32-bit LLVM IR from LeanKey/BootSelfTest.lean via lean-native..."
"${LEAN_NATIVE}" compile-llvm \
  --arch wasm32 \
  --input "${REPO_ROOT}/LeanKey/BootSelfTest.lean" \
  -o "${BUILD_DIR}/BootSelfTest.raw.ll"

sed \
  -e 's/target datalayout = .*/target datalayout = "e-m:e-p:32:32-i64:64-n32-S128"/' \
  -e 's/target triple = .*/target triple = "riscv32-unknown-none-elf"/' \
  -e 's/"target-cpu"="[^"]*"//g' \
  "${BUILD_DIR}/BootSelfTest.raw.ll" > "${BUILD_DIR}/BootSelfTest.rv32.ll"

echo "[2/4] Compiling RV32IMAC objects (crt0.S + usb_cdc.c + mmio.c + BootSelfTest.rv32.ll)..."
RV_CFLAGS=(--target=riscv32-unknown-none-elf -march=rv32imac -mabi=ilp32 -Oz -ffreestanding -fno-builtin -fno-stack-protector -ffunction-sections -fdata-sections -Wall -Wextra)

"${CLANG}" "${RV_CFLAGS[@]}" -DLEANKEY_LEGACY_SELFTEST -c "${REPO_ROOT}/hw/crt0.S" -o "${BUILD_DIR}/crt0.o"
"${CLANG}" "${RV_CFLAGS[@]}" -c "${REPO_ROOT}/plugins/bao1x/hal/usb_cdc.c" -o "${BUILD_DIR}/usb_cdc.o"
"${CLANG}" "${RV_CFLAGS[@]}" -I"${REPO_ROOT}/plugins/bao1x/hal" -c "${REPO_ROOT}/hw/mmio.c" -o "${BUILD_DIR}/mmio.o"
"${CLANG}" "${RV_CFLAGS[@]}" -Wno-override-module -c "${BUILD_DIR}/BootSelfTest.rv32.ll" -o "${BUILD_DIR}/BootSelfTest.o"

echo "[3/4] Linking freestanding RV32IMAC ELF @ 0x60060300..."
"${LLD}" -z max-page-size=4 -T "${REPO_ROOT}/hw/link.ld" --gc-sections \
  "${BUILD_DIR}/crt0.o" \
  "${BUILD_DIR}/usb_cdc.o" \
  "${BUILD_DIR}/mmio.o" \
  "${BUILD_DIR}/BootSelfTest.o" \
  -o "${BUILD_DIR}/leankey-gate1.elf"

# Fail-closed symbol hygiene check: 0 malloc / free / lean_alloc symbols in final ELF
if "${NM}" "${BUILD_DIR}/leankey-gate1.elf" | grep -E 'malloc|free|lean_alloc'; then
  echo "ERROR: unexpected heap symbol in freestanding ELF!" >&2
  exit 1
fi

"${OBJCOPY}" -O binary "${BUILD_DIR}/leankey-gate1.elf" "${BUILD_DIR}/leankey-gate1.bin"

echo "[4/4] Signing with Baochip dev.key (Ed25519ph) & packing UF2..."
python3 "${REPO_ROOT}/scripts/baosign_uf2.py" \
  "${BUILD_DIR}/leankey-gate1.bin" \
  -o "${BUILD_DIR}/leankey-gate1.uf2"

ls -lh "${BUILD_DIR}/leankey-gate1.elf" "${BUILD_DIR}/leankey-gate1.bin" "${BUILD_DIR}/leankey-gate1.uf2"
