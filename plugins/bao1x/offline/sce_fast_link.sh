#!/usr/bin/env bash
set -euo pipefail
flags=(--target=riscv32-unknown-none-elf -march=rv32imac -mabi=ilp32 -ffreestanding -c
       -Wall -Wextra -Werror -fno-stack-protector -ffunction-sections -fdata-sections)
for name in sce_fast sce_fast_resident sce_fast_bridge sce_fast_check; do
    clang-18 "${flags[@]}" -O2 -std=c99 -fstack-usage "../../hal/$name.c" -o "$name.o"
done

test "$(grep -c 'call ptr @l_LeanKey_Fast_permute(' ../chain/Sponge.ll)" = 3
test "$(grep -c 'call ptr @l_LeanKey_Fast_sponge(' ../chain/Work.ll)" = 8
test "$(grep -c 'call ptr @l_LeanKey_Fast_sponge(' ../chain/Chain.ll)" = 3
test "$(grep -c 'call ptr @l_LeanKey_Fast_chainF___redArg(' ../chain/Wots.ll)" = 1
test "$(grep -c 'call ptr @l_LeanKey_Fast_forsLevel(' ../chain/Fors.ll)" = 4
test "$(grep -c 'call ptr @l_LeanKey_Fast_tryCounter(' ../chain/Wots.ll)" = 4

sed -e '/^target datalayout/d' -e '/^target triple/d' \
    -e 's/@l_LeanKey_Fast_permute(/@leankey_sce_permute(/g' ../chain/Sponge.ll |
    clang-18 "${flags[@]}" -Wno-override-module -x ir - -emit-llvm -o Sponge.bc

sed -e '/^target datalayout/d' -e '/^target triple/d' \
    -e 's/@l_LeanKey_Fast_sponge(/@leankey_sce_sponge(/g' ../chain/Work.ll |
    clang-18 "${flags[@]}" -Wno-override-module -x ir - -emit-llvm -o Work.bc

{
    printf '%s\n' 'declare ptr @leankey_sce_chainF(i64, ptr, i32, i32)'
    sed -e '/^target datalayout/d' -e '/^target triple/d' \
        -e 's/@l_LeanKey_Fast_sponge(/@leankey_sce_sponge(/g' \
        -e 's/call ptr @l_LeanKey_Fast_chainF___redArg(/call ptr @leankey_sce_chainF(/g' ../chain/Chain.ll
} | clang-18 "${flags[@]}" -Wno-override-module -x ir - -emit-llvm -o Chain.bc

{
    printf '%s\n' 'declare ptr @leankey_sce_forsLevel(ptr, i32, i32, i32, i32)'
    sed -e '/^target datalayout/d' -e '/^target triple/d' \
        -e 's/call ptr @l_LeanKey_Fast_forsLevel(/call ptr @leankey_sce_forsLevel(/g' ../chain/Fors.ll
} | clang-18 "${flags[@]}" -Wno-override-module -x ir - -emit-llvm -o Fors.bc

{
    printf '%s\n' 'declare ptr @leankey_sce_tryCounter(ptr, i32, i32, i32, i32, i32)'
    sed -e '/^target datalayout/d' -e '/^target triple/d' \
        -e 's/@l_LeanKey_Fast_chainF___redArg(/@leankey_sce_chainF(/g' \
        -e 's/call ptr @l_LeanKey_Fast_tryCounter(/call ptr @leankey_sce_tryCounter(/g' ../chain/Wots.ll
} | clang-18 "${flags[@]}" -Wno-override-module -x ir - -emit-llvm -o Wots.bc

llvm-link-18 ../chain/{arena-rv,Lanes,Permute}.bc Sponge.bc Chain.bc Work.bc Wots.bc Fors.bc \
    ../chain/{Signer,Demo,Journal,Device}.bc "$@" -o linked.bc
exports=l_LeanKey_Fast_permute,l_LeanKey_Fast_signF,l_LeanKey_Fast_sealReply,arena
exports+=,l_LeanKey_Fast_wotsValues,l_LeanKey_Fast_put32,l_LeanKey_Fast_copy
exports+=,lean_native_rt_byte_array_uget,lean_native_rt_byte_array_uset,lean_native_rt_box
opt-18 -passes='internalize,globaldce' -internalize-public-api-list="$exports${EXTRA_EXPORTS:-}" linked.bc -o selected.bc
clang-18 "${flags[@]}" -O3 -mllvm -unroll-threshold=3000 -fstack-usage selected.bc -o selected.o
for sym in leankey_sce_sponge leankey_sce_chainF leankey_sce_forsLevel leankey_sce_tryCounter; do
    llvm-nm-18 selected.o | grep " U ${sym}\$"
done
