#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
(cd refs/lean-sphincs && sha256sum --check SHA256SUMS)
plugin=$PWD/plugins/bao1x
python=${UNICORN_PYTHON:-$plugin/build/venv/bin/python}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
entry=l_LeanKey_Fast_verifyWotsF
flags=(--target=riscv32-unknown-none-elf -march=rv32imac -mabi=ilp32 -ffreestanding -c)
modules=(Lanes Permute Sponge Work Chain Wots VerifyWots)
lake build LeanKey.Fast.VerifyWots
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
clang-18 "${flags[@]}" -O3 -mllvm -inline-threshold=1000 -fstack-usage base.bc -o wots.o
clang-18 "${flags[@]}" -Oz -std=c99 -Wall -Wextra -Werror -fstack-usage "$plugin/hal/arena_fill.c" -o fill.o
ld.lld-18 --image-base=0xf000 --wrap=memset -e "$entry" -Ttext=0x10000 --defsym=arena=0x40000 wots.o fill.o -o chain.elf
llvm-nm-18 chain.elf > chain.nm
awk -v entry="$entry" '
    NF != 3 || !($2 == "t" && ($3 ~ /^\.LBB[0-9]+_[0-9]+$/ || $3 == "l_LeanKey_Fast_permute" ||
                               $3 == "l_LeanKey_Fast_sponge") ||
                 $2 == "r" && $3 ~ /^\.LJTI[0-9]+_[0-9]+$/ ||
                 $2 == "A" && $3 == "arena" && $1 == "00040000" ||
                 $2 == "T" && ($3 == entry || $3 == "__wrap_memset")) {print; exit 1}
    {seen[$3]++}
    END {if (seen[entry] != 1 || seen["arena"] != 1 || seen["__wrap_memset"] != 1 ||
             seen["l_LeanKey_Fast_permute"] != 1 || seen["l_LeanKey_Fast_sponge"] != 1) exit 1}' chain.nm
awk -F '\t' -v entry="$entry" '
    NF != 3 || $3 != "static" || $2 !~ /^[0-9]+$/ {print; exit 1}
    {sub(/^.*:/, "", $1); seen[FILENAME, $1]++; total += $2}
    END {print "Static stack sum:", total, "bytes"
         if (NR != 4 || total > 512 || !seen["wots.su", entry] || !seen["fill.su", "__wrap_memset"] ||
             !seen["wots.su", "l_LeanKey_Fast_permute"] || !seen["wots.su", "l_LeanKey_Fast_sponge"]) exit 1}' wots.su fill.su
cat wots.su fill.su
llvm-readelf-18 -r chain.elf > chain.relocations
grep -q 'There are no relocations' chain.relocations
llvm-objcopy-18 -O binary chain.elf chain.bin
echo '272c443cd09a67876eb2a744a12cbaa86020e463c777fa8e0fcf93a253b3ee84  chain.elf' | sha256sum --check
echo 'cffccb9206ddd4b7e4e37263a619e08747a74bbe3232320df30f6041c9a7b372  chain.bin' | sha256sum --check
PYTHONPATH="$plugin/../../../lean-native/scripts" python3 -B - "$entry" <<'PY'
from pathlib import Path
import sys
from check_rv32_scalar import extract_definitions

extract_definitions(Path('chain.elf'), [sys.argv[1], '__wrap_memset'], None)
PY
"$python" -B "$plugin/offline/verify_wots.py"
