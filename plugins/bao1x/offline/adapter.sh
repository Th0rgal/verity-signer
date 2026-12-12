#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build/adapter
cd build/adapter
flags=(--target=riscv32-unknown-none-elf -march=rv32imac -mabi=ilp32 -ffreestanding
       -Wall -Wextra -Werror -fno-stack-protector -ffunction-sections -fdata-sections -c)
for name in device usb_cdc; do
    clang-18 "${flags[@]}" -O2 -std=c99 -fstack-usage "../../hal/$name.c" -o "$name.o"
done
clang-18 "${flags[@]}" ../../../../hw/crt0.S -o crt0.o
ld.lld-18 -r --gc-sections -u _start --wrap=memset crt0.o device.o usb_cdc.o \
    ../chain/signer.o ../chain/fill.o -o adapter.o
llvm-nm-18 adapter.o > adapter.nm
llvm-objdump-18 -dr adapter.o > adapter.dis
llvm-readelf-18 -r adapter.o > adapter.relocations
llvm-size-18 adapter.o
for report in device.su usb_cdc.su ../chain/{signer,fill}.su; do
    test -s "$report"
    awk -F '\t' 'NF != 3 || $3 != "static" || $2 !~ /^[0-9]+$/ || $2 > 512 {print; exit 1}' "$report"
done
awk '$NF ~ /^(malloc|free|calloc|realloc|lean_(alloc|apply)_.*|usb_cdc_puts)$/ {print; exit 1}' adapter.nm
diff -u <(printf '%s\n' _ebss _edata _sbss _sdata _sidata _stack_top journal_commit journal_read | LC_ALL=C sort) \
        <(awk '$1 == "U" {print $2}' adapter.nm | LC_ALL=C sort)
echo 'PASS RV32 relocatable adapter: only linker layout and storage backend remain unresolved'
