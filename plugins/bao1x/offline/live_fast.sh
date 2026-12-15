#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
root=$PWD
mkdir -p plugins/bao1x/build/live-fast
cd plugins/bao1x/build/live-fast
flags=(--target=riscv32-unknown-none-elf -march=rv32imac -mabi=ilp32 -ffreestanding -c
       -Wall -Wextra -Werror -fno-stack-protector -ffunction-sections -fdata-sections)
sed '/^target datalayout/d; /^target triple/d' ../provision/Provision.ll |
    clang-18 "${flags[@]}" -Wno-override-module -x ir - -emit-llvm -o Provision.bc
export EXTRA_EXPORTS=,l_LeanKey_Fast_provisionF,l_LeanKey_Fast_provisionDigestF,l_LeanKey_Fast_completeProvisionedDemo
EXTRA_EXPORTS+=,l_LeanKey_Fast_prepareDemo,l_LeanKey_Fast_Journal_target,l_LeanKey_Fast_replySize
EXTRA_EXPORTS+=,l_LeanKey_Fast_matchesDemo
EXTRA_EXPORTS+=,l_LeanKey_Fast_Journal_demoWord,l_LeanKey_Fast_Journal_decodeDemo
bash ../../offline/sce_fast_link.sh Provision.bc
objects=(selected.o sce_fast.o sce_fast_resident.o sce_fast_check.o sce_fast_bridge.o)
for name in live usb_cdc persistence charged retained journal; do
    clang-18 "${flags[@]}" -O2 -std=c99 -fstack-usage "../../hal/$name.c" -o "$name.o"
    if llvm-nm-18 -u "$name.o" | grep -Eq ' (memset|memcpy|memmove)$'; then exit 1; fi
    objects+=("$name.o")
done
clang-18 "${flags[@]}" "$root/hw/crt0.S" -o crt0.o
ld.lld-18 -z max-page-size=4 --no-relax --gc-sections --wrap=memset -u sce_fast_retained -T "$root/hw/link.ld" \
    -Map=live.map crt0.o "${objects[@]}" ../chain/fill.o -o live.elf
llvm-nm-18 live.elf > live.nm
llvm-readelf-18 -l -r live.elf > live.headers
llvm-objdump-18 -d live.elf > live.dis
grep -q 'There are no relocations' live.headers
test -z "$(llvm-nm-18 -u live.elf)"
if grep -Eq 'malloc|calloc|realloc|lean_alloc|lean_apply' live.nm; then exit 1; fi
for report in "${objects[@]/%.o/.su}" ../chain/fill.su; do
    test -s "$report"
    awk -F '\t' 'NF != 3 || $3 != "static" || $2 !~ /^[0-9]+$/ || $2 > 512 {print; exit 1}' "$report"
done
llvm-objcopy-18 -O binary live.elf live.bin
llvm-size-18 live.elf
sha256sum live.elf live.bin
