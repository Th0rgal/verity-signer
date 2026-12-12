#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build/adapter
cd build/adapter
flags=(--target=riscv32-unknown-none-elf -march=rv32imac -mabi=ilp32 -ffreestanding
       -Wall -Wextra -Werror -fno-stack-protector -ffunction-sections -fdata-sections -c)
for name in device usb_cdc journal; do
    clang-18 "${flags[@]}" -O2 -std=c99 -fstack-usage "../../hal/$name.c" -o "$name.o"
done
opt-18 -passes='internalize,globaldce' \
    -internalize-public-api-list=l_LeanKey_Fast_Journal_demoWord,l_LeanKey_Fast_Journal_decodeDemo \
    ../chain/Journal.bc -o record.bc
clang-18 "${flags[@]}" -O2 -fstack-usage record.bc -o record.o
clang-18 "${flags[@]}" ../../../../hw/crt0.S -o crt0.o
ld.lld-18 -r --gc-sections -u _start --wrap=memset crt0.o device.o usb_cdc.o journal.o record.o \
    ../chain/signer.o ../chain/fill.o -o adapter.o
llvm-nm-18 adapter.o > adapter.nm
llvm-objdump-18 -dr adapter.o > adapter.dis
llvm-readelf-18 -r adapter.o > adapter.relocations
llvm-size-18 adapter.o
for report in device.su usb_cdc.su journal.su record.su ../chain/{signer,fill}.su; do
    test -s "$report"
    awk -F '\t' 'NF != 3 || $3 != "static" || $2 !~ /^[0-9]+$/ || $2 > 512 {print; exit 1}' "$report"
done
awk '$NF ~ /^(malloc|free|calloc|realloc|lean_(alloc|apply)_.*|usb_cdc_puts)$/ {print; exit 1}' adapter.nm
diff -u <(printf '%s\n' _ebss _edata _sbss _sdata _sidata _stack_top storage_commit_block storage_read_block | LC_ALL=C sort) \
        <(awk '$1 == "U" {print $2}' adapter.nm | LC_ALL=C sort)
echo 'PASS RV32 relocatable adapter: only linker layout and storage backend remain unresolved'
clang-18 "${flags[@]}" -O2 -std=c99 ../../offline/record_fixture.c -o record_fixture.o
ld.lld-18 -e journal_read -Ttext=0x10000 -Tbss=0x20000 journal.o record.o record_fixture.o -o record.elf
llvm-nm-18 record.elf > record.nm
llvm-objcopy-18 -O binary record.elf record.bin
sha256sum adapter.o record.bin
../venv/bin/python -B ../../offline/record.py
ld.lld-18 -e _trap_reset -Ttext=0x10000 --defsym=arena=0x40003 --defsym=leankey_hw_entry=0x18000 \
    --defsym=_stack_top=0x30000 --defsym=_sidata=0 --defsym=_sdata=0 --defsym=_edata=0 \
    --defsym=_sbss=0 --defsym=_ebss=0 crt0.o -o trap.elf
llvm-objcopy-18 -O binary trap.elf trap.bin
llvm-nm-18 trap.elf > trap.nm
sha256sum crt0.o trap.bin
../venv/bin/python -B ../../offline/trap.py
ld.lld-18 -z max-page-size=4 --no-relax --gc-sections -T ../../../../hw/link.ld \
    -Map=layout.map adapter.o record_fixture.o -o layout.elf
llvm-nm-18 layout.elf > layout.nm
llvm-readelf-18 -l -r layout.elf > layout.headers
llvm-objdump-18 -d layout.elf > layout.dis
grep -q 'There are no relocations' layout.headers
test -z "$(llvm-nm-18 -u layout.elf)"
sha256sum layout.elf
../venv/bin/python -B ../../offline/layout.py
