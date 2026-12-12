#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
root=$PWD
mkdir -p plugins/bao1x/build/probe
cd plugins/bao1x/build/probe
flags=(--target=riscv32-unknown-none-elf -march=rv32imac -mabi=ilp32 -ffreestanding -c
       -Wall -Wextra -Werror -fno-stack-protector -ffunction-sections -fdata-sections)
for name in chain_probe usb_cdc; do
    clang-18 "${flags[@]}" -O2 -std=c99 -fstack-usage "../../hal/$name.c" -o "$name.o"
done
clang-18 "${flags[@]}" "$root/hw/crt0.S" -o crt0.o
opt-18 -passes='internalize,globaldce' -internalize-public-api-list=arena,l_LeanKey_Fast_chainF___redArg \
    ../chain/all-rv.bc -o probe.bc
clang-18 "${flags[@]}" -O3 -fstack-usage probe.bc -o probe.o
clang-18 "${flags[@]}" -Oz -std=c99 -fstack-usage ../../hal/arena_fill.c -o fill.o
ld.lld-18 -z max-page-size=4 --no-relax --gc-sections --wrap=memset -T "$root/hw/link.ld" \
    -Map=probe.map crt0.o chain_probe.o usb_cdc.o probe.o fill.o -o probe.elf
llvm-nm-18 probe.elf > probe.nm
llvm-readelf-18 -l -r probe.elf > probe.headers
llvm-objdump-18 -d probe.elf > probe.dis
grep -q 'There are no relocations' probe.headers
test -z "$(llvm-nm-18 -u probe.elf)"
if grep -Eq 'malloc|calloc|realloc|lean_alloc|lean_apply|storage_|journal_|signF|keygenF|completeDemo' probe.nm; then exit 1; fi
for report in chain_probe.su usb_cdc.su probe.su fill.su; do
    test -s "$report"
    awk -F '\t' 'NF != 3 || $3 != "static" || $2 !~ /^[0-9]+$/ || $2 > 512 {print; exit 1}' "$report"
done
llvm-objcopy-18 -O binary probe.elf probe.bin
llvm-size-18 probe.elf
../venv/bin/python -B ../../offline/probe.py
python3 -B "$root/scripts/baosign_uf2.py" probe.bin -o probe.uf2
sha256sum probe.elf probe.bin probe.uf2
