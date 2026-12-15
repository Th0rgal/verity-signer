#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
if [[ $# -gt 1 || ( $# -eq 1 && $1 != --proof ) ]]; then
    echo "usage: $0 [--proof]" >&2
    exit 2
fi
root=$PWD
plugin=$PWD/plugins/bao1x
python=${UNICORN_PYTHON:-$plugin/build/venv/bin/python}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
capture=l_LeanKey_Fast_capturePublic
prepare=l_LeanKey_Fast_prepareFixed
flags=(--target=riscv32-unknown-none-elf -march=rv32imac -mabi=ilp32 -ffreestanding -c)
if [[ ${1:-} == --proof ]]; then
    lake build Spec.Fast.Verify
else
    lake build LeanKey.Fast.Verify
fi
for module in Work Demo Verify; do
    lake env ../lean-native/.lake/build/bin/lean-native emit-llvm \
        "LeanKey/Fast/$module.lean" -o "$out/$module.ll"
    sed -e 's/@lp_leankey_LeanKey_Fast_/@l_LeanKey_Fast_/g' -e '/^target datalayout/d; /^target triple/d' \
        "$out/$module.ll" | clang-18 "${flags[@]}" -Wno-override-module -x ir - -emit-llvm -o "$out/$module.bc"
done
cd "$out"
clang-18 "${flags[@]}" -O3 -std=c99 -Wall -Wextra -Werror -DBAO1X_FIXED_SNAPSHOT -emit-llvm "$plugin/offline/arena.c" -o arena.bc
llvm-link-18 arena.bc Work.bc Demo.bc Verify.bc -o all.bc
opt-18 -passes=internalize,globaldce -internalize-public-api-list="$capture,$prepare,arena,snapshot" all.bc -o base.bc
clang-18 "${flags[@]}" -O3 -mllvm -unroll-threshold=3000 -fstack-usage base.bc -o fixed.o
clang-18 "${flags[@]}" -Oz -std=c99 -Wall -Wextra -Werror -fstack-usage "$plugin/hal/arena_fill.c" -o fill.o
ld.lld-18 --image-base=0xf000 --wrap=memset -e "$capture" -Ttext=0x10000 --defsym=arena=0x40000 --defsym=snapshot=0x60000 fixed.o fill.o -o chain.elf
llvm-nm-18 chain.elf > chain.nm
awk 'NF != 3 || !($2 == "t" && $3 ~ /^\.LBB[0-9]+_[0-9]+$/ ||
                 $2 == "A" && $3 ~ /^(arena|snapshot)$/ ||
                 $2 == "T" && $3 ~ /^(__wrap_memset|l_LeanKey_Fast_(capturePublic|prepareFixed))$/) ||
     seen[$3]++ {print; exit 1}
     $2 != "t" {count++}
     END {if (count != 5) exit 1}' chain.nm
awk -F '\t' -v capture="$capture" -v prepare="$prepare" '
    NF != 3 || $3 != "static" || $2 !~ /^[0-9]+$/ || $2 > 512 {print; exit 1}
    {sub(/^.*:/, "", $1); seen[FILENAME, $1]++}
    END {if (NR != 3 || !seen["fixed.su", capture] || !seen["fixed.su", prepare] ||
             !seen["fill.su", "__wrap_memset"]) exit 1}' fixed.su fill.su
cat fixed.su fill.su
llvm-readelf-18 -r chain.elf > chain.relocations
grep -q 'There are no relocations' chain.relocations
llvm-objcopy-18 -O binary chain.elf chain.bin
echo '6e3ea5a62cc279b0224661e0aaed6d9700c72dbfe9d0ec1474bd1dbda74bf4aa  chain.elf' | sha256sum --check
echo '056cfef52c5db8778c4424351a1835820344f24cf0eeb6ac74b607c435fa4678  chain.bin' | sha256sum --check
if [[ ${1:-} == --proof ]]; then
    elf=$PWD/chain.elf
    (cd "$root" && python3 -B scripts/check_capture_body.py "$elf")
fi
"$python" -B "$plugin/offline/prepare_fixed.py"
