#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
(cd refs/lean-sphincs && grep '  evm/sphincs\.py$' SHA256SUMS | sha256sum --check -)
plugin=$PWD/plugins/bao1x
out=$plugin/build/chain
mkdir -p "$out"
entry=l_LeanKey_Fast_chainF___redArg
flags=(--target=riscv32-unknown-none-elf -march=rv32imac -mabi=ilp32 -Oz
       -ffunction-sections -ffreestanding -fstack-usage -c)
for module in Permute Lanes Sponge Chain; do
    lake env ../lean-native/.lake/build/bin/lean-native emit-llvm \
        "LeanKey/Fast/$module.lean" -o "$out/$module.ll"
    sed '/^target datalayout/d; /^target triple/d' "$out/$module.ll" |
        clang-18 "${flags[@]}" -Wno-override-module -x ir - -o "$out/$module.o"
    llvm-objcopy-18 --redefine-sym lp_leankey_LeanKey_Fast_sponge=l_LeanKey_Fast_sponge \
        --redefine-sym lp_leankey_LeanKey_Fast_permute=l_LeanKey_Fast_permute "$out/$module.o"
done
cd "$out"
clang-18 "${flags[@]}" -std=c99 -Wall -Wextra -Werror "$plugin/offline/arena.c" -o arena.o
ld.lld-18 -r --gc-sections -u "$entry" {Permute,Lanes,Sponge,Chain}.o -o chain-all.o
ld.lld-18 --gc-sections -e "$entry" -Ttext=0x10000 --defsym=arena=0x40000 \
    chain-all.o arena.o -o chain.elf
llvm-nm-18 chain.elf > chain.nm
awk '$(NF-1) == "U" || $NF ~ /^(malloc|free|calloc|realloc|lean_(alloc|apply)_.*)$/ {print; exit 1}' chain.nm
for report in {Permute,Lanes,Sponge,Chain,arena}.su; do
    test -s "$report"
    awk -F '\t' 'NF != 3 || $3 != "static" || $2 !~ /^[0-9]+$/ || $2 > 512 {print; exit 1}' "$report"
done
llvm-objcopy-18 -O binary chain.elf chain.bin
"$plugin/build/venv/bin/python" -B "$plugin/offline/check.py"
