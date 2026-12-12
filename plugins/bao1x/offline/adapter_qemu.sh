#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
(cd refs/lean-sphincs && sha256sum --check SHA256SUMS)
export ROOT=$PWD
cd plugins/bao1x/build
output=$(mktemp -d adapter-qemu.XXXXXXXX)
echo "QEMU artifacts: $output"
cd "$output"
flags=(--target=riscv32-unknown-none-elf -march=rv32imac -mabi=ilp32 -ffreestanding -c)
clang-18 "${flags[@]}" -O2 -Wall -Wextra -Werror -std=c99 -fstack-usage ../../offline/adapter_qemu.c -o fixture.o
clang-18 "${flags[@]}" ../../offline/adapter_qemu.S -o start.o
test -s fixture.su
awk -F '\t' 'NF != 3 || $3 != "static" || $2 !~ /^[0-9]+$/ || $2 > 512 {print; exit 1}' fixture.su
ld.lld-18 --no-relax --wrap=memset -Map=adapter.map start.o fixture.o ../adapter/device.o \
    ../chain/signer.o ../chain/fill.o -o adapter.elf
llvm-nm-18 adapter.elf > adapter.nm
awk '$(NF-1) == "U" || $NF ~ /^(malloc|free|calloc|realloc|lean_(alloc|apply)_.*)$/ {print; exit 1}' adapter.nm
llvm-readelf-18 -r adapter.elf > adapter.relocations
grep -q 'There are no relocations' adapter.relocations
llvm-objdump-18 -d adapter.elf > adapter.dis
llvm-size-18 adapter.elf
sha256sum adapter.elf ../adapter/device.o ../chain/{signer,fill}.o
qemu-riscv32 --version | head -1
time timeout 1800 qemu-riscv32 adapter.elf > qemu.sig 2> watermark.bin
python3 -B ../../offline/verify_qemu.py
python3 -B - <<'PY'
from pathlib import Path
from struct import unpack
used, = unpack('<I', Path('watermark.bin').read_bytes())
if not 0 < used < 4096:
    raise SystemExit('invalid stack watermark')
print(f'PASS one-shot RV32 adapter and wipe, measured stack watermark {used}/4096 bytes')
PY
