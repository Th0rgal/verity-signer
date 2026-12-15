#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
(cd refs/lean-sphincs && sha256sum --check SHA256SUMS)
plugin=$PWD/plugins/bao1x
python=${UNICORN_PYTHON:-$plugin/build/venv/bin/python}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
flags=(--target=riscv32-unknown-none-elf -march=rv32imac -mabi=ilp32 -ffreestanding -c)
modules=(Lanes Permute Sponge Work Fors VerifyFors)
lake build LeanKey.Fast.VerifyFors
for module in "${modules[@]}"; do
    lake env ../lean-native/.lake/build/bin/lean-native emit-llvm \
        "LeanKey/Fast/$module.lean" -o "$out/$module.ll"
    sed -e 's/@lp_leankey_LeanKey_Fast_/@l_LeanKey_Fast_/g' -e '/^target datalayout/d; /^target triple/d' \
        "$out/$module.ll" | clang-18 "${flags[@]}" -Wno-override-module -x ir - -emit-llvm -o "$out/$module.bc"
done
cd "$out"
clang-18 "${flags[@]}" -O3 -std=c99 -Wall -Wextra -Werror -emit-llvm "$plugin/offline/arena.c" -o arena.bc
llvm-link-18 arena.bc "${modules[@]/%/.bc}" -o all.bc
clang-18 "${flags[@]}" -Oz -std=c99 -Wall -Wextra -Werror -fstack-usage "$plugin/hal/arena_fill.c" -o fill.o

replay() (
    local entry=l_LeanKey_Fast_$1 helper=l_LeanKey_Fast_$2 threshold=$3 elf_pin=$4 bin_pin=$5
    echo "Checking $entry"
    mkdir "$1"
    cd "$1"
    opt-18 -passes=internalize,globaldce -internalize-public-api-list="$entry,arena" ../all.bc -o base.bc
    clang-18 "${flags[@]}" -O3 -mllvm "$threshold" -fstack-usage base.bc -o fors.o
    ld.lld-18 --image-base=0xf000 --wrap=memset -e "$entry" -Ttext=0x10000 --defsym=arena=0x40000 fors.o ../fill.o -o chain.elf
    llvm-nm-18 chain.elf > chain.nm
    awk -v entry="$entry" -v helper="$helper" '
    NF != 3 || !($2 == "t" && ($3 ~ /^\.LBB[0-9]+_[0-9]+$/ || $3 == helper || $3 == "l_LeanKey_Fast_hashWork") ||
                 $2 == "r" && $3 ~ /^\.LJTI[0-9]+_[0-9]+$/ ||
                 $2 == "A" && $3 == "arena" && $1 == "00040000" ||
                 $2 == "T" && ($3 == entry || $3 == "__wrap_memset")) {print; exit 1}
    {seen[$3]++}
    END {if (seen[entry] != 1 || seen["arena"] != 1 || seen["__wrap_memset"] != 1 ||
             seen[helper] != 1 || seen["l_LeanKey_Fast_hashWork"] != 1) exit 1}' chain.nm
    awk -F '\t' -v entry="$entry" -v helper="$helper" '
    NF != 3 || $3 != "static" || $2 !~ /^[0-9]+$/ {print; exit 1}
    {sub(/^.*:/, "", $1); seen[FILENAME, $1]++; total += $2}
    END {print "Static stack sum:", total, "bytes"
         if (NR != 4 || total > 512 || !seen["fors.su", entry] || !seen["../fill.su", "__wrap_memset"] ||
             !seen["fors.su", helper] || !seen["fors.su", "l_LeanKey_Fast_hashWork"]) exit 1}' fors.su ../fill.su
    cat fors.su ../fill.su
    llvm-readelf-18 -r chain.elf > chain.relocations
    grep -q 'There are no relocations' chain.relocations
    llvm-objcopy-18 -O binary chain.elf chain.bin
    printf '%s  chain.elf\n%s  chain.bin\n' "$elf_pin" "$bin_pin" | sha256sum --check
    PYTHONPATH="$plugin/../../../lean-native/scripts" python3 -B - "$entry" <<'PY'
from pathlib import Path
import sys
from check_rv32_scalar import extract_definitions

extract_definitions(Path('chain.elf'), [sys.argv[1], '__wrap_memset'], None)
PY
    "$python" -B "$plugin/offline/verify_fors.py" "$1"
)

replay verifyForsColumn address -unroll-threshold=3000 \
    c432fe912330f917c92390205e519b881b53dfb266c903668c855644fad2b928 \
    11ca7942581aaa5f81b7a7732045771694233feac2c5b0bd82fb34e030460032
replay verifyForsF permute -inline-threshold=1000 \
    0847238b369ff199cf256e3a56eada2e12d617afab663c4f9e822abb68265f59 \
    5eec2d2131d2f4775bdcf01822c354a65a91368bbf6d69c219dbda1036c67f83
