#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
if [[ $# -gt 1 || ( $# -eq 1 && $1 != --proof ) ]]; then
    echo 'usage: checked_provision.sh [--proof]' >&2
    exit 2
fi
root=$PWD
(cd refs/lean-sphincs && sha256sum --check SHA256SUMS)
plugin=$PWD/plugins/bao1x
python=${UNICORN_PYTHON:-$plugin/build/venv/bin/python}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
flags=(--target=riscv32-unknown-none-elf -march=rv32imac -mabi=ilp32 -ffreestanding -c)
modules=(Lanes Permute Sponge Chain Work Wots Fors Signer Demo Journal Device Provision Verify
         VerifyDigest VerifyFors VerifyWots VerifyPath VerifyLayers VerifyFull VerifySeal CheckedProvision)
lake build LeanKey.Fast.CheckedProvision
for module in "${modules[@]}"; do
    lake env ../lean-native/.lake/build/bin/lean-native emit-llvm \
        "LeanKey/Fast/$module.lean" -o "$out/$module.ll"
    sed 's/@lp_leankey_LeanKey_Fast_/@l_LeanKey_Fast_/g' "$out/$module.ll" > "$out/$module.host.ll"
    sed '/^target datalayout/d; /^target triple/d' "$out/$module.host.ll" > "$out/$module.ir"
    clang-18 "${flags[@]}" -Wno-override-module -x ir "$out/$module.ir" -emit-llvm -o "$out/$module.bc"
done
cd "$out"
for source in arena checked_entry; do
    clang-18 "${flags[@]}" -O3 -std=c99 -Wall -Wextra -Werror -DBAO1X_FIXED_SNAPSHOT \
        -emit-llvm "$plugin/offline/$source.c" -o "$source.bc"
done
llvm-link-18 arena.bc checked_entry.bc "${modules[@]/%/.bc}" -o all.bc
opt-18 -passes=internalize,globaldce -internalize-public-api-list=checked_entry,arena,snapshot all.bc -o base.bc
clang-18 "${flags[@]}" -Oz -std=c99 -Wall -Wextra -Werror -fstack-usage "$plugin/hal/arena_fill.c" -o fill.o
clang-18 "${flags[@]}" -Oz -std=c99 -Wall -Wextra -Werror -fstack-usage -x c - -o copy.o <<'C'
#include <stddef.h>
#include <stdint.h>
extern uint8_t arena[65536];
void *__wrap_memcpy(void *destination, const void *source, size_t count) {
    uintptr_t dst = (uintptr_t)destination - (uintptr_t)arena;
    uintptr_t src = (uintptr_t)source - (uintptr_t)arena;
    if (dst > sizeof arena || src > sizeof arena || count > sizeof arena - dst || count > sizeof arena - src)
        __builtin_trap();
    volatile uint8_t *bytes = destination;
    for (size_t index = 0; index < count; ++index)
        bytes[index] = ((const uint8_t *)source)[index];
    return destination;
}
C
clang-18 "${flags[@]}" -O3 -mllvm -inline-threshold=1000 -fstack-usage base.bc -o checked.o
ld.lld-18 --image-base=0xf000 --wrap=memset --wrap=memcpy -e checked_entry -Ttext=0x10000 \
    --defsym=arena=0x40000 --defsym=snapshot=0x60000 checked.o fill.o copy.o -o chain.elf
llvm-nm-18 chain.elf > chain.nm
llvm-size-18 chain.elf
llvm-objcopy-18 -O binary chain.elf chain.bin
echo 'd9c679a7834ed470f403f1a3d94a9a56f99af5a6af3b9f4328d28ded7b8b21ad  chain.elf' | sha256sum --check
echo '1b9d3e64b56a9921a035a3b8ac9831d11c1b1b355eaa728f2207cfeddc6f3869  chain.bin' | sha256sum --check
if [[ ${1:-} == --proof ]]; then
    python3 -B "$root/scripts/check_checked_entry.py" "$out/chain.elf"
    python3 -B "$root/scripts/test_checked_entry.py" "$out/chain.elf"
    "$python" -B "$plugin/offline/test_journal_branch.py" "$out/chain.elf"
fi
llvm-readelf-18 -r chain.elf > chain.relocations
grep -q 'There are no relocations' chain.relocations
awk '
    BEGIN {
        split("permute xorLanes chainF___redArg wotsChains wotsSignF levelsF leavesF pathF verifyLayerF completeCheckedF", names)
        for (index_ in names) kind["l_LeanKey_Fast_" names[index_]] = "t"
        kind["lean_native_rt_dec"] = "t"
        kind["checked_entry"] = kind["__wrap_memset"] = kind["__wrap_memcpy"] = "T"
    }
    FILENAME == "chain.nm" {
        if (NF != 3) exit 1
        if ($2 == "t" && $3 ~ /^\.LBB[0-9]+_[0-9]+$/ || $2 == "r" && $3 ~ /^\.LJTI[0-9]+_[0-9]+$/) next
        if ($2 == "A" && $3 == "arena" && $1 == "00040000") {arena++; next}
        if ($2 == "A" && $3 == "snapshot" && $1 == "00060000") {snapshot++; next}
        if (!($3 in kind) || kind[$3] != $2) {print; exit 1}
        symbols[$3]++; next
    }
    {
        sub(/^.*:/, "", $1)
        if (NF != 3 || !($1 in kind) || $3 != "static" || $2 !~ /^[0-9]+$/ || $2 > 512) exit 1
        frames[$1]++; total += $2
    }
    END {
        print "Static frame sum:", total, "bytes"
        if (total > 1184 || arena != 1 || snapshot != 1) exit 1
        for (name in kind) if (symbols[name] != 1 || frames[name] != 1) {print name; exit 1}
    }' chain.nm checked.su fill.su copy.su
PYTHONPATH="$plugin/../../../lean-native/scripts" python3 -B - <<'PY'
from pathlib import Path
from check_rv32_scalar import extract_definitions
extract_definitions(Path('chain.elf'), ['checked_entry', '__wrap_memset', '__wrap_memcpy'], None)
PY
for source in arena provision; do
    clang-18 -O3 -std=c99 -Wall -Wextra -Werror -emit-llvm -c "$plugin/offline/$source.c" -o "$source.host.bc"
done
llvm-link-18 arena.host.bc provision.host.bc {Lanes,Permute,Sponge,Chain,Work,Wots,Fors,Signer,Demo,Journal,Device,Provision}.host.ll -o fixture.bc
opt-18 -passes=internalize,globaldce -internalize-public-api-list=main fixture.bc -o fixture-base.bc
clang-18 -O3 -mllvm -unroll-threshold=10000 fixture-base.bc -o fixture
./fixture > public.bin
layer=$(awk '$3 == "l_LeanKey_Fast_verifyLayerF" {print $1}' chain.nm)
"$python" -Bu "$plugin/offline/checked_provision.py" public.bin "$layer"
