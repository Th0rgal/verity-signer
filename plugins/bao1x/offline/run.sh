#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
(cd refs/lean-sphincs && sha256sum --check SHA256SUMS)
plugin=$PWD/plugins/bao1x
out=$plugin/build/chain
mkdir -p "$out"
entry=l_LeanKey_Fast_chainF___redArg
flags=(--target=riscv32-unknown-none-elf -march=rv32imac -mabi=ilp32 -ffreestanding -c)
modules=(Lanes Permute Sponge Chain Work Wots Fors Signer Demo Journal Device)
for module in "${modules[@]}"; do
    lake env ../lean-native/.lake/build/bin/lean-native emit-llvm \
        "LeanKey/Fast/$module.lean" -o "$out/$module.ll"
    sed -i 's/@lp_leankey_LeanKey_Fast_/@l_LeanKey_Fast_/g' "$out/$module.ll"
    sed '/^target datalayout/d; /^target triple/d' "$out/$module.ll" |
        clang-18 "${flags[@]}" -Wno-override-module -x ir - -emit-llvm -o "$out/$module.bc"
done
cd "$out"
clang-18 "${flags[@]}" -O3 -std=c99 -Wall -Wextra -Werror -emit-llvm "$plugin/offline/arena.c" -o arena-rv.bc
exports=("$entry" l_LeanKey_Fast_keygenF l_LeanKey_Fast_signF l_LeanKey_Fast_sealReply
         l_LeanKey_Fast_replySize lean_native_rt_byte_array_uget lean_native_rt_byte_array_uset
         lean_native_rt_box l_LeanKey_Fast_demoTicket l_LeanKey_Fast_finishDemo arena
         l_LeanKey_Fast_prepareDemo l_LeanKey_Fast_completeDemo l_LeanKey_Fast_Journal_target
         l_LeanKey_Fast_Journal_acknowledge)
llvm-link-18 arena-rv.bc "${modules[@]/%/.bc}" -o all-rv.bc
opt-18 -passes='internalize,globaldce' -internalize-public-api-list="$(IFS=,; echo "${exports[*]}")" \
    all-rv.bc -o base-rv.bc
clang-18 "${flags[@]}" -O3 -mllvm -unroll-threshold=3000 -fstack-usage base-rv.bc -o signer.o
clang-18 "${flags[@]}" -Oz -std=c99 -Wall -Wextra -Werror -fstack-usage "$plugin/hal/arena_fill.c" -o fill.o
ld.lld-18 --wrap=memset -e "$entry" -Ttext=0x10000 --defsym=arena=0x40000 -Map=chain.map signer.o fill.o -o chain.elf
llvm-nm-18 chain.elf > chain.nm
awk '$(NF-1) == "U" || $NF ~ /^(malloc|free|calloc|realloc|lean_(alloc|apply)_.*)$/ {print; exit 1}' chain.nm
test -s signer.su && test -s fill.su
awk -F '\t' 'NF != 3 || $3 != "static" || $2 !~ /^[0-9]+$/ || $2 > 512 {print; exit 1}' signer.su fill.su
llvm-readelf-18 -r chain.elf > chain.relocations
grep -q 'There are no relocations' chain.relocations
llvm-objcopy-18 -O binary chain.elf chain.bin
llvm-size-18 chain.elf
llvm-objdump-18 -d chain.elf > chain.dis
"$plugin/build/venv/bin/python" -B -u "$plugin/offline/check.py" "$@"
