#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
plugin=$PWD/plugins/bao1x
python=${UNICORN_PYTHON:-$plugin/build/venv/bin/python}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
entry=l_LeanKey_Fast_prepareVerify
flags=(--target=riscv32-unknown-none-elf -march=rv32imac -mabi=ilp32 -ffreestanding -c)
lake build LeanKey.Fast.Verify
for module in Work Demo Verify; do
    lake env ../lean-native/.lake/build/bin/lean-native emit-llvm \
        "LeanKey/Fast/$module.lean" -o "$out/$module.ll"
    sed -e 's/@lp_leankey_LeanKey_Fast_/@l_LeanKey_Fast_/g' -e '/^target datalayout/d; /^target triple/d' \
        "$out/$module.ll" | clang-18 "${flags[@]}" -Wno-override-module -x ir - -emit-llvm -o "$out/$module.bc"
done
cd "$out"
clang-18 "${flags[@]}" -O3 -std=c99 -Wall -Wextra -Werror -emit-llvm "$plugin/offline/arena.c" -o arena.bc
llvm-link-18 arena.bc Work.bc Demo.bc Verify.bc -o all.bc
opt-18 -passes=internalize,globaldce -internalize-public-api-list="$entry,arena" all.bc -o base.bc
clang-18 "${flags[@]}" -O3 -mllvm -unroll-threshold=3000 -fstack-usage base.bc -o verify.o
clang-18 "${flags[@]}" -Oz -std=c99 -Wall -Wextra -Werror -fstack-usage "$plugin/hal/arena_fill.c" -o fill.o
ld.lld-18 --wrap=memset -e "$entry" -Ttext=0x10000 --defsym=arena=0x40000 verify.o fill.o -o chain.elf
llvm-nm-18 chain.elf > chain.nm
awk '$(NF-1) == "U" || $NF ~ /^(malloc|free|calloc|realloc|lean_(alloc|apply)_.*)$/ {print; exit 1}' chain.nm
test -s verify.su && test -s fill.su
awk -F '\t' 'NF != 3 || $3 != "static" || $2 !~ /^[0-9]+$/ || $2 > 512 {print; exit 1}' verify.su fill.su
cat verify.su fill.su
llvm-readelf-18 -r chain.elf > chain.relocations
grep -q 'There are no relocations' chain.relocations
llvm-objcopy-18 -O binary chain.elf chain.bin
echo '5cf73a2bdf89e6edba6969d4c4600835781beda0d3c85fcc03894160424ee75c  chain.elf' | sha256sum --check
PYTHONPATH="$plugin/offline" "$python" -B - <<'PY'
from check import ARENA, SIZE, call, machine

cpu = machine()
source = bytearray(1 + index % 251 for index in range(SIZE))
for status in range(256):
    source[646] = status
    expected = bytearray(SIZE)
    if status:
        expected[646] = 1
    else:
        for start, stop in [(432, 450), (482, 500), (500, 536), (23000, 28646)]:
            expected[start:stop] = source[start:stop]
    cpu.mem_write(ARENA, bytes(source))
    if call(cpu, 'l_LeanKey_Fast_prepareVerify', ARENA) != ARENA:
        raise ValueError(f'wrong arena pointer for status {status}')
    if cpu.mem_read(ARENA, SIZE) != expected:
        raise ValueError(f'wrong arena contents for status {status}')
print('PASS RV32IMAC prepareVerify: 256 statuses, full arena and return checks')
PY
