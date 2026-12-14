#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
(cd refs/lean-sphincs && sha256sum --check SHA256SUMS)
plugin=$PWD/plugins/bao1x
python=${UNICORN_PYTHON:-$plugin/build/venv/bin/python}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
entry=l_LeanKey_Fast_verifyFullF
flags=(--target=riscv32-unknown-none-elf -march=rv32imac -mabi=ilp32 -ffreestanding -c)
modules=(Lanes Permute Sponge Chain Work Wots Fors Signer VerifyDigest VerifyFors VerifyWots VerifyPath VerifyLayers VerifyFull)
lake build LeanKey.Fast.VerifyFull
for module in "${modules[@]}"; do
    lake env ../lean-native/.lake/build/bin/lean-native emit-llvm \
        "LeanKey/Fast/$module.lean" -o "$out/$module.ll"
    sed -e 's/@lp_leankey_LeanKey_Fast_/@l_LeanKey_Fast_/g' -e '/^target datalayout/d; /^target triple/d' \
        "$out/$module.ll" | clang-18 "${flags[@]}" -Wno-override-module -x ir - -emit-llvm -o "$out/$module.bc"
done
cd "$out"
clang-18 "${flags[@]}" -O3 -std=c99 -Wall -Wextra -Werror -emit-llvm "$plugin/offline/arena.c" -o arena.bc
clang-18 "${flags[@]}" -O3 -std=c99 -Wall -Wextra -Werror -emit-llvm -x c - -o release.bc <<'C'
#include <stdint.h>
extern uint8_t arena[65536];
void lean_native_rt_dec(void *buffer) {
    if (buffer != arena)
        __builtin_trap();
}
C
llvm-link-18 arena.bc release.bc "${modules[@]/%/.bc}" -o all.bc
opt-18 -passes=internalize,globaldce -internalize-public-api-list="$entry,arena" all.bc -o base.bc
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
clang-18 "${flags[@]}" -O3 -mllvm -inline-threshold=1000 -fstack-usage base.bc -o full.o
ld.lld-18 --image-base=0xf000 --wrap=memset --wrap=memcpy -e "$entry" -Ttext=0x10000 \
    --defsym=arena=0x40000 full.o fill.o copy.o -o chain.elf
llvm-nm-18 chain.elf > chain.nm
llvm-size-18 chain.elf
llvm-objcopy-18 -O binary chain.elf chain.bin
awk -v entry="$entry" '
    BEGIN {
        kind[entry] = kind["__wrap_memset"] = kind["__wrap_memcpy"] = "T"
        kind["lean_native_rt_dec"] = kind["l_LeanKey_Fast_permute"] = kind["l_LeanKey_Fast_sponge"] = "t"
        kind["l_LeanKey_Fast_verifyWotsF"] = kind["l_LeanKey_Fast_verifyPathF"] = "t"
    }
    FILENAME == "chain.nm" {
        if (NF != 3) {print; exit 1}
        if ($2 == "t" && $3 ~ /^\.LBB[0-9]+_[0-9]+$/ || $2 == "r" && $3 ~ /^\.LJTI[0-9]+_[0-9]+$/) next
        if ($2 == "A" && $3 == "arena" && $1 == "00040000") {arena++; next}
        if (!($3 in kind) || kind[$3] != $2) {print; exit 1}
        symbols[$3]++; next
    }
    {
        sub(/^.*:/, "", $1)
        if (NF != 3 || !($1 in kind) || $3 != "static" || $2 !~ /^[0-9]+$/) {print; exit 1}
        frames[$1]++; total += $2
    }
    END {
        print "Static stack sum:", total, "bytes"
        if (total > 512 || arena != 1) exit 1
        for (name in kind) if (symbols[name] != 1 || frames[name] != 1) {print name; exit 1}
    }' chain.nm full.su fill.su copy.su
cat full.su fill.su copy.su
llvm-readelf-18 -r chain.elf > chain.relocations
grep -q 'There are no relocations' chain.relocations
echo '65b1f6476cd3bfe165ee9343667036395719d250b9b9324c46b2c31f28ca6f1e  chain.elf' | sha256sum --check
echo '27dbb9bb8f6e016e3d23637ec193d54632fb666e2165759f807db62a9b885a37  chain.bin' | sha256sum --check
PYTHONPATH="$plugin/../../../lean-native/scripts" python3 -B - "$entry" <<'PY'
from pathlib import Path
import sys
from check_rv32_scalar import extract_definitions

extract_definitions(Path('chain.elf'), [sys.argv[1], '__wrap_memset', '__wrap_memcpy'], None)
PY
"$python" -B "$plugin/offline/verify_full.py"
