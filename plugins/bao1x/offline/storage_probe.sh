#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
root=$PWD
mkdir -p plugins/bao1x/build/storage-probe
cd plugins/bao1x/build/storage-probe
flags=(--target=riscv32-unknown-none-elf -march=rv32imac -mabi=ilp32 -ffreestanding -c
       -Wall -Wextra -Werror -fno-stack-protector -ffunction-sections -fdata-sections)
for name in storage_probe usb_cdc persistence; do
    clang-18 "${flags[@]}" -O2 -std=c99 -fstack-usage "../../hal/$name.c" -o "$name.o"
    awk -F '\t' 'NF != 3 || $3 != "static" || $2 !~ /^[0-9]+$/ || $2 > 512 {print; exit 1}' "$name.su"
done
clang-18 "${flags[@]}" "$root/hw/crt0.S" -o crt0.o
ld.lld-18 -z max-page-size=4 --no-relax --gc-sections -T "$root/hw/link.ld" \
    -Map=storage.map crt0.o storage_probe.o usb_cdc.o persistence.o -o storage.elf
llvm-nm-18 storage.elf > storage.nm
llvm-readelf-18 -l -r storage.elf > storage.headers
llvm-objdump-18 -d storage.elf > storage.dis
grep -q 'There are no relocations' storage.headers
test -z "$(llvm-nm-18 -u storage.elf)"
if grep -Eq 'malloc|calloc|realloc|commit|increment|keygen|signF' storage.nm; then exit 1; fi
llvm-objcopy-18 -O binary storage.elf storage.bin
llvm-size-18 storage.elf
sha256sum storage.elf storage.bin
