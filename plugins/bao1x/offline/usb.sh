#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build/usb
cd build/usb
flags=(--target=riscv32-unknown-none-elf -march=rv32imac -mabi=ilp32 -std=c99 -O2
       -Wall -Wextra -Werror -ffreestanding -fstack-usage -c)
clang-18 "${flags[@]}" ../../hal/usb_cdc.c -o usb.o
clang-18 "${flags[@]}" ../../offline/usb_fixture.c -o fixture.o
ld.lld-18 -e fixture_init -Ttext=0x10000 -Tbss=0x20000 fixture.o -o fixture.elf
llvm-nm-18 fixture.elf > fixture.nm
awk '$(NF-1) == "U" || $NF ~ /^(malloc|free|calloc|realloc|lean_(alloc|apply)_.*)$/ {print; exit 1}' fixture.nm
awk -F '\t' 'NF != 3 || $3 != "static" || $2 !~ /^[0-9]+$/ || $2 > 512 {print; exit 1}' usb.su fixture.su
llvm-objcopy-18 -O binary fixture.elf fixture.bin
sha256sum usb.o fixture.bin
../venv/bin/python -B ../../offline/usb.py
