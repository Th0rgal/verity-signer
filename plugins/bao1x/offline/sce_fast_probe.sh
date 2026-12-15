#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
root=$PWD
(cd refs/lean-sphincs && sha256sum --check SHA256SUMS)
lake env lean -DwarningAsError=true verification/FastSceEquiv.lean

plugin=$PWD/plugins/bao1x
chain_dir=$plugin/build/chain
flags=(--target=riscv32-unknown-none-elf -march=rv32imac -mabi=ilp32 -ffreestanding -c
       -Wall -Wextra -Werror -fno-stack-protector -ffunction-sections -fdata-sections)

# Populate plugins/bao1x/build/chain/ if not yet built.
if [[ ! -f "$chain_dir/signer.o" || ! -f "$chain_dir/Sponge.ll" ]]; then
    mkdir -p "$chain_dir"
    lean_native=$PWD/../lean-native/.lake/build/bin/lean-native
    test -x "$lean_native"
    modules=(Lanes Permute Sponge Chain Work Wots Fors Signer Demo Journal Device)
    for module in "${modules[@]}"; do
        lake env "$lean_native" emit-llvm "LeanKey/Fast/$module.lean" -o "$chain_dir/$module.ll"
        sed -i 's/@lp_leankey_LeanKey_Fast_/@l_LeanKey_Fast_/g' "$chain_dir/$module.ll"
        sed '/^target datalayout/d; /^target triple/d' "$chain_dir/$module.ll" |
            clang-18 "${flags[@]}" -Wno-override-module -x ir - -emit-llvm -o "$chain_dir/$module.bc"
    done
    clang-18 "${flags[@]}" -O3 -std=c99 -Wall -Wextra -Werror -emit-llvm "$plugin/offline/arena.c" -o "$chain_dir/arena-rv.bc"
    clang-18 -O3 -std=c99 -Wall -Wextra -Werror -emit-llvm -c "$plugin/offline/arena.c" -o "$chain_dir/arena.bc"
    exports=(l_LeanKey_Fast_chainF___redArg l_LeanKey_Fast_keygenF l_LeanKey_Fast_signF l_LeanKey_Fast_sealReply
             l_LeanKey_Fast_replySize lean_native_rt_byte_array_uget lean_native_rt_byte_array_uset
             lean_native_rt_box l_LeanKey_Fast_demoTicket l_LeanKey_Fast_finishDemo arena
             l_LeanKey_Fast_prepareDemo l_LeanKey_Fast_completeDemo l_LeanKey_Fast_Journal_target
             l_LeanKey_Fast_Journal_acknowledge)
    (
        cd "$chain_dir"
        llvm-link-18 arena-rv.bc "${modules[@]/%/.bc}" -o all-rv.bc
        opt-18 -passes='internalize,globaldce' -internalize-public-api-list="$(IFS=,; echo "${exports[*]}")" \
            all-rv.bc -o base-rv.bc
        clang-18 "${flags[@]}" -O3 -mllvm -unroll-threshold=3000 -fstack-usage base-rv.bc -o signer.o
        clang-18 "${flags[@]}" -Oz -std=c99 -Wall -Wextra -Werror -fstack-usage "$plugin/hal/arena_fill.c" -o fill.o
    )
fi

mkdir -p "plugins/bao1x/build/sce-fast-probe"
cd "plugins/bao1x/build/sce-fast-probe"
clang-18 -O3 -emit-llvm -c ../../offline/public_tree.c -o public_tree.bc
llvm-link-18 ../chain/arena.bc public_tree.bc ../chain/{Lanes,Permute,Sponge,Chain,Work,Wots,Fors,Signer}.ll -o host.bc
opt-18 -passes='internalize,globaldce' -internalize-public-api-list=main host.bc -o keygen.bc
clang-18 -O3 -mllvm -unroll-threshold=10000 keygen.bc -o keygen
./keygen > tree.bin
test "$(stat -c %s tree.bin)" = 37090
printf '%s\n' '.section .rodata' '.global public_tree' 'public_tree:' '.incbin "tree.bin"' |
    clang-18 "${flags[@]}" -x assembler-with-cpp - -o tree.o

bash ../../offline/sce_fast_link.sh
objects=(selected.o sce_fast.o sce_fast_resident.o sce_fast_check.o sce_fast_bridge.o)
reports=(selected.su sce_fast.su sce_fast_resident.su sce_fast_check.su sce_fast_bridge.su)
flags+=(-DLEANKEY_SCE)

for name in sign_probe usb_cdc; do
    clang-18 "${flags[@]}" -O2 -std=c99 -fstack-usage "../../hal/$name.c" -o "$name.o"
done
clang-18 "${flags[@]}" "$root/hw/crt0.S" -o crt0.o
ld.lld-18 -z max-page-size=4 --no-relax --gc-sections --wrap=memset -u sce_fast_retained -T "$root/hw/link.ld" \
    -Map=sign.map crt0.o sign_probe.o usb_cdc.o "${objects[@]}" tree.o ../chain/fill.o -o sign.elf

llvm-nm-18 sign.elf > sign.nm
llvm-readelf-18 -l -r sign.elf > sign.headers
llvm-objdump-18 -d sign.elf > sign.dis
grep -q 'There are no relocations' sign.headers
test -z "$(llvm-nm-18 -u sign.elf)"
if grep -Eq 'malloc|calloc|realloc|lean_alloc|lean_apply|storage_|journal_' sign.nm; then exit 1; fi
grep ' T l_LeanKey_Fast_signF$' sign.nm
for report in sign_probe.su usb_cdc.su "${reports[@]}" ../chain/fill.su; do
    test -s "$report"
    awk -F '\t' 'NF != 3 || $3 != "static" || $2 !~ /^[0-9]+$/ || $2 > 512 {print; exit 1}' "$report"
done
llvm-objcopy-18 -O binary sign.elf sign.bin
llvm-size-18 sign.elf
sha256sum tree.bin sign.elf sign.bin
