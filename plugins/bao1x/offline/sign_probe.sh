#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
root=$PWD
(cd refs/lean-sphincs && sha256sum --check SHA256SUMS)
case ${1:-software} in
    software) output=sign-probe ;;
    sce) output=sce-probe ;;
    *) exit 2 ;;
esac
mkdir -p "plugins/bao1x/build/$output"
cd "plugins/bao1x/build/$output"
clang-18 -O3 -emit-llvm -c ../../offline/public_tree.c -o public_tree.bc
llvm-link-18 ../chain/arena.bc public_tree.bc ../chain/{Lanes,Permute,Sponge,Chain,Work,Wots,Fors,Signer}.ll -o host.bc
opt-18 -passes='internalize,globaldce' -internalize-public-api-list=main host.bc -o keygen.bc
clang-18 -O3 -mllvm -unroll-threshold=10000 keygen.bc -o keygen
./keygen > tree.bin
test "$(stat -c %s tree.bin)" = 37090
flags=(--target=riscv32-unknown-none-elf -march=rv32imac -mabi=ilp32 -ffreestanding -c
       -Wall -Wextra -Werror -fno-stack-protector -ffunction-sections -fdata-sections)
printf '%s\n' '.section .rodata' '.global public_tree' 'public_tree:' '.incbin "tree.bin"' |
    clang-18 "${flags[@]}" -x assembler-with-cpp - -o tree.o
objects=(../chain/signer.o)
reports=(../chain/signer.su)
if [[ $output == sce-probe ]]; then
    bash ../../offline/sce_link.sh
    objects=(selected.o sce.o sce_check.o sce_bridge.o)
    reports=(selected.su sce.su sce_check.su sce_bridge.su)
    flags+=(-DLEANKEY_SCE)
fi
for name in sign_probe usb_cdc; do
    clang-18 "${flags[@]}" -O2 -std=c99 -fstack-usage "../../hal/$name.c" -o "$name.o"
done
clang-18 "${flags[@]}" "$root/hw/crt0.S" -o crt0.o
ld.lld-18 -z max-page-size=4 --no-relax --gc-sections --wrap=memset -T "$root/hw/link.ld" \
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
