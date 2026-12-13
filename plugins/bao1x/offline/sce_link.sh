#!/usr/bin/env bash
set -euo pipefail
flags=(--target=riscv32-unknown-none-elf -march=rv32imac -mabi=ilp32 -ffreestanding -c
       -Wall -Wextra -Werror -fno-stack-protector -ffunction-sections -fdata-sections)
for name in sce sce_bridge sce_check; do
    clang-18 "${flags[@]}" -O2 -std=c99 -fstack-usage "../../hal/$name.c" -o "$name.o"
done
test "$(grep -c 'call ptr @l_LeanKey_Fast_permute(' ../chain/Sponge.ll)" = 3
sed -e '/^target datalayout/d' -e '/^target triple/d' \
    -e 's/@l_LeanKey_Fast_permute(/@leankey_sce_permute(/g' ../chain/Sponge.ll |
    clang-18 "${flags[@]}" -Wno-override-module -x ir - -emit-llvm -o Sponge.bc
llvm-link-18 ../chain/{arena-rv,Lanes,Permute}.bc Sponge.bc ../chain/{Chain,Work,Wots,Fors,Signer,Demo,Journal,Device}.bc "$@" -o linked.bc
exports=l_LeanKey_Fast_permute,l_LeanKey_Fast_signF,l_LeanKey_Fast_sealReply,arena
exports+=,lean_native_rt_byte_array_uget,lean_native_rt_byte_array_uset,lean_native_rt_box
opt-18 -passes='internalize,globaldce' -internalize-public-api-list="$exports${EXTRA_EXPORTS:-}" linked.bc -o selected.bc
clang-18 "${flags[@]}" -O3 -mllvm -unroll-threshold=3000 -fstack-usage selected.bc -o selected.o
llvm-nm-18 selected.o | grep ' U leankey_sce_permute$'
