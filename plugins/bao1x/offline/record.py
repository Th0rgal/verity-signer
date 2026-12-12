"""Exercise the RV32 record bridge using RAM, never board storage."""

from pathlib import Path
from struct import pack
import sys

from unicorn import Uc, UC_ARCH_RISCV, UC_MODE_RISCV32
from unicorn.riscv_const import UC_RISCV_REG_A0, UC_RISCV_REG_RA, UC_RISCV_REG_SP, UC_RISCV_REG_PC

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'scripts'))
from gen_scheme_kat import collect

VECTOR = collect((ROOT / 'refs/lean-sphincs/formal/Tests/Spec.lean').read_text())
PUBLIC = bytes.fromhex(''.join(VECTOR['publicKey']['hex']))
SYMBOLS = {name: int(address, 16) for address, kind, name in
           map(str.split, Path('record.nm').read_text().splitlines()) if kind in ('T', 'B')}
BLOCKS = SYMBOLS['blocks']
OUTPUT = 0x24000
RETURN = 0x2F000
cpu = Uc(UC_ARCH_RISCV, UC_MODE_RISCV32)
cpu.mem_map(0x10000, 0x20000)
cpu.mem_write(0x10000, Path('record.bin').read_bytes())


def call(name, *args):
    cpu.reg_write(UC_RISCV_REG_SP, 0x30000)
    cpu.reg_write(UC_RISCV_REG_RA, RETURN)
    for index, value in enumerate(args):
        cpu.reg_write(UC_RISCV_REG_A0 + index, value)
    cpu.emu_start(SYMBOLS[name], RETURN, count=5000)
    if cpu.reg_read(UC_RISCV_REG_PC) != RETURN or cpu.reg_read(UC_RISCV_REG_SP) != 0x30000:
        raise AssertionError('record call failed to return')
    return cpu.reg_read(UC_RISCV_REG_A0)


def record(slot, ticket):
    return pack('<II', 0x4c4b1a00 + slot, 340000) + PUBLIC[:16] + pack('<II', ticket, ticket ^ 0xffffffff)


def check(pair, expected):
    cpu.mem_write(BLOCKS, pair)
    if call('journal_read', OUTPUT) != int(expected is not None):
        raise AssertionError(f'wrong acceptance: {pair.hex()}')
    if expected is not None and cpu.mem_read(OUTPUT, 8) != pack('<II', *expected):
        raise AssertionError('wrong recovered tickets')


old = record(0, 339998) + record(1, 339999)
new = record(0, 340000) + record(1, 339999)
check(bytes(64), None)
check(b'\xff' * 64, None)
check(old[32:] + old[:32], None)
check(record(0, 0) + record(1, 0), (0, 0))
check(record(0, 340001) + old[32:], None)
for bit in range(512):
    damaged = bytearray(old)
    damaged[bit // 8] ^= 1 << (bit % 8)
    check(bytes(damaged), None)
for cut in range(33):
    torn = new[:cut] + old[cut:]
    check(torn, {old: (339998, 339999), new: (340000, 339999)}.get(torn))
for slot, ticket in ((0, 0), (1, 340001), (0, 0xffffffff), (2, 1), (0xffffffff, 1)):
    if call('journal_commit', slot, ticket) or cpu.mem_read(BLOCKS, 64) != new:
        raise AssertionError('invalid write accepted')
for slot, ticket in ((0, 340000), (1, 1)):
    cpu.mem_write(BLOCKS, old)
    expected = bytearray(old)
    expected[32 * slot:32 * (slot + 1)] = record(slot, ticket)
    if call('journal_commit', slot, ticket) != 1 or cpu.mem_read(BLOCKS, 64) != expected:
        raise AssertionError('encoded slot or peer mismatch')
print('PASS RV32 demo records: pinned key tag, 512 bit flips, 33 prefix cuts, bounds and peer preservation')
