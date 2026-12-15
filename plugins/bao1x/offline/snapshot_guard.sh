#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
offline=$PWD
python=${UNICORN_PYTHON:-$offline/../build/venv/bin/python}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cd "$out"
get=lean_native_rt_byte_array_uget
set_byte=lean_native_rt_byte_array_uset
clang-18 --target=riscv32-unknown-none-elf -march=rv32imac -mabi=ilp32 -ffreestanding \
    -O3 -std=c99 -Wall -Wextra -Werror -DBAO1X_FIXED_SNAPSHOT -ffunction-sections \
    -fstack-usage -c "$offline/arena.c" -o guard.o
ld.lld-18 --gc-sections -e "$get" -u "$set_byte" -Ttext=0x10000 \
    --defsym=arena=0x40000 --defsym=snapshot=0x60000 guard.o -o guard.elf
llvm-nm-18 guard.elf > guard.nm
llvm-objdump-18 -d guard.elf > guard.dis
awk -F '\t' 'NF != 3 || $2 != "0" || $3 != "static" {exit 1} END {if (NR < 2) exit 1}' guard.su
llvm-objcopy-18 -O binary guard.elf guard.bin
"$python" -B "$offline/snapshot_guard.py"
