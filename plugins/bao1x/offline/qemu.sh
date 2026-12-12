#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
(cd refs/lean-sphincs && sha256sum --check SHA256SUMS)
export ROOT=$PWD
cd plugins/bao1x/build
output=$(mktemp -d qemu.XXXXXXXX)
echo "QEMU artifacts: $output"
cp chain/chain.{elf,bin} "$output/"
cd "$output"
sha256sum chain.bin
llvm-objcopy-18 -O binary chain.elf qemu-source.bin
cmp chain.bin qemu-source.bin
address() {
    llvm-nm-18 chain.elf | awk -v sym="l_LeanKey_Fast_$1" '$3 == sym && $2 == "T" {print "0x" $1}'
}
clang-18 --target=riscv32-unknown-none-elf -march=rv32imac -mabi=ilp32 -c \
    -DFINISH="$(address completeDemo)" -DSIZEFN="$(address replySize)" ../../offline/qemu.S -o qemu.o
ld.lld-18 --no-relax --section-start=.image=0x10000 -Ttext=0x30000 -Tbss=0x40000 qemu.o -o qemu.elf
llvm-objcopy-18 --dump-section .image=qemu-image.bin qemu.elf
cmp chain.bin qemu-image.bin
sha256sum chain.elf qemu.elf "$(command -v qemu-riscv32)"
qemu-riscv32 --version | head -1
time timeout 1800 qemu-riscv32 qemu.elf > qemu.sig
python3 -B - <<'PY'
from hashlib import sha256
from pathlib import Path
import os
import sys

root = Path(os.environ['ROOT'])
sys.path[:0] = [str(root / 'scripts'), str(root / 'refs/lean-sphincs/evm')]
import gen_scheme_kat
import sphincs

blocks = gen_scheme_kat.collect((root / 'refs/lean-sphincs/formal/Tests/Spec.lean').read_text())
public, expected = [bytes.fromhex(''.join(blocks[name]['hex'])) for name in ('publicKey', 'signature')]
signature = Path('qemu.sig').read_bytes()
if len(signature) != 5646 or signature != expected or not sphincs.verify(public, bytes(range(160, 196)), signature):
    raise SystemExit('RV32 demo signature mismatch')
print('PASS QEMU RV32 completeDemo simulated final journal ticket', sha256(signature).hexdigest())
PY
