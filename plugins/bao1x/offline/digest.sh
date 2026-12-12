#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
(cd refs/lean-sphincs && sha256sum --check SHA256SUMS)
cd plugins/bao1x/build
mkdir -p digest
cd digest
exports=l_LeanKey_Fast_digestAt,l_LeanKey_Fast_forsIndex,l_LeanKey_Fast_indexF,arena
exports+=,l_LeanKey_Fast_digitSum,l_LeanKey_Fast_tryCounter,l_LeanKey_Fast_selectF
opt-18 -passes='internalize,globaldce' -internalize-public-api-list="$exports" ../chain/all-rv.bc -o digest.bc
clang-18 --target=riscv32-unknown-none-elf -march=rv32imac -mabi=ilp32 -ffreestanding -c \
    -O3 -mllvm -unroll-threshold=3000 -fstack-usage digest.bc -o digest.o
ld.lld-18 --wrap=memset -e l_LeanKey_Fast_digestAt -Ttext=0x10000 --defsym=arena=0x40000 \
    digest.o ../chain/fill.o -o chain.elf
llvm-nm-18 chain.elf > chain.nm
awk '$(NF-1) == "U" || $NF ~ /^(malloc|free|calloc|realloc|lean_(alloc|apply)_.*)$/ {print; exit 1}' chain.nm
test -s digest.su
awk -F '\t' 'NF != 3 || $3 != "static" || $2 !~ /^[0-9]+$/ || $2 > 512 {print; exit 1}' digest.su
llvm-objcopy-18 -O binary chain.elf chain.bin
sha256sum chain.bin
../venv/bin/python -B ../../offline/digest.py
