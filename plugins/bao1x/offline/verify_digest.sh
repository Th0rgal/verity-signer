#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
(cd refs/lean-sphincs && sha256sum --check SHA256SUMS)
plugin=$PWD/plugins/bao1x
python=${UNICORN_PYTHON:-$plugin/build/venv/bin/python}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
entry=l_LeanKey_Fast_verifyDigestF
flags=(--target=riscv32-unknown-none-elf -march=rv32imac -mabi=ilp32 -ffreestanding -c)
modules=(Lanes Permute Sponge Work Signer VerifyDigest)
lake build LeanKey.Fast.VerifyDigest
for module in "${modules[@]}"; do
    lake env ../lean-native/.lake/build/bin/lean-native emit-llvm \
        "LeanKey/Fast/$module.lean" -o "$out/$module.ll"
    sed -e 's/@lp_leankey_LeanKey_Fast_/@l_LeanKey_Fast_/g' -e '/^target datalayout/d; /^target triple/d' \
        "$out/$module.ll" | clang-18 "${flags[@]}" -Wno-override-module -x ir - -emit-llvm -o "$out/$module.bc"
done
cd "$out"
clang-18 "${flags[@]}" -O3 -std=c99 -Wall -Wextra -Werror -emit-llvm "$plugin/offline/arena.c" -o arena.bc
llvm-link-18 arena.bc "${modules[@]/%/.bc}" -o all.bc
opt-18 -passes=internalize,globaldce -internalize-public-api-list="$entry,arena" all.bc -o base.bc
clang-18 "${flags[@]}" -O3 -mllvm -unroll-threshold=3000 -fstack-usage base.bc -o digest.o
clang-18 "${flags[@]}" -Oz -std=c99 -Wall -Wextra -Werror -fstack-usage "$plugin/hal/arena_fill.c" -o fill.o
ld.lld-18 --image-base=0xf000 --wrap=memset -e "$entry" -Ttext=0x10000 --defsym=arena=0x40000 digest.o fill.o -o chain.elf
llvm-nm-18 chain.elf > chain.nm
awk -v entry="$entry" '
    NF != 3 || !($2 == "t" && $3 ~ /^\.LBB[0-9]+_[0-9]+$/ ||
                 $2 == "r" && $3 ~ /^\.LJTI[0-9]+_[0-9]+$/ ||
                 $2 == "A" && $3 == "arena" ||
                 $2 == "T" && ($3 == entry || $3 == "__wrap_memset")) {print; exit 1}
    {seen[$3]++}
    END {if (seen[entry] != 1 || seen["arena"] != 1 || seen["__wrap_memset"] != 1) exit 1}' chain.nm
awk -F '\t' -v entry="$entry" '
    NF != 3 || $3 != "static" || $2 !~ /^[0-9]+$/ {print; exit 1}
    {sub(/^.*:/, "", $1); seen[FILENAME, $1]++; total += $2}
    END {if (NR != 2 || total > 512 || !seen["digest.su", entry] ||
             !seen["fill.su", "__wrap_memset"]) exit 1}' digest.su fill.su
cat digest.su fill.su
llvm-readelf-18 -r chain.elf > chain.relocations
grep -q 'There are no relocations' chain.relocations
llvm-objcopy-18 -O binary chain.elf chain.bin
echo 'a643d4e925ef295fa2c2c272dec522c49f09b9ad936fdc670fb577a8a9cc6b40  chain.elf' | sha256sum --check
echo '67301a575564386e486e7a24eef3370b6051427a1eabe70530364ea699017f2d  chain.bin' | sha256sum --check
PYTHONPATH="$plugin/../../../lean-native/scripts" python3 -B -c 'from pathlib import Path; from check_rv32_scalar import load_table; load_table(Path("chain.elf").read_bytes(), False)'
"$python" -B "$plugin/offline/verify_digest.py"
