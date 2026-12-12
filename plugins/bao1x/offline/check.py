from pathlib import Path
from random import Random
import sys

from unicorn import (Uc, UcError, UC_ARCH_RISCV, UC_MODE_RISCV32, UC_ERR_EXCEPTION,
                     UC_PROT_READ, UC_PROT_WRITE, UC_PROT_EXEC)
from unicorn.riscv_const import (UC_RISCV_REG_A0, UC_RISCV_REG_PC, UC_RISCV_REG_RA,
                                 UC_RISCV_REG_SP)

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'refs/lean-sphincs/evm'))
import sphincs as oracle

ENTRY = 'l_LeanKey_Fast_chainF___redArg'
CODE = 0x10000
RETURN = 0x1fffc
STACK = 0x30000
SIZE = 4096
SYMBOLS = {name: int(address, 16) for address, kind, name in
           map(str.split, Path('chain.nm').read_text().splitlines()) if kind in ('T', 'A')}
ARENA = SYMBOLS['arena']
IMAGE = Path('chain.bin').read_bytes()


def machine():
    cpu = Uc(UC_ARCH_RISCV, UC_MODE_RISCV32)
    cpu.mem_map(CODE, 65536, UC_PROT_READ | UC_PROT_EXEC)
    cpu.mem_write(CODE, IMAGE)
    cpu.mem_map(STACK - SIZE, SIZE, UC_PROT_READ | UC_PROT_WRITE)
    cpu.mem_map(ARENA, SIZE, UC_PROT_READ | UC_PROT_WRITE)
    return cpu


def call(cpu, symbol, *args):
    cpu.reg_write(UC_RISCV_REG_SP, STACK)
    cpu.reg_write(UC_RISCV_REG_RA, RETURN)
    for index, value in enumerate(args):
        cpu.reg_write(UC_RISCV_REG_A0 + index, value)
    cpu.emu_start(SYMBOLS[symbol], RETURN, timeout=10_000_000)
    if cpu.reg_read(UC_RISCV_REG_PC) != RETURN or cpu.reg_read(UC_RISCV_REG_SP) != STACK:
        raise RuntimeError(f'{symbol}: timeout or invalid return')
    return cpu.reg_read(UC_RISCV_REG_A0)


def check_traps():
    for name, args in [('byte_array_uget', (ARENA, SIZE, 0)),
                       ('byte_array_uset', (ARENA, 0, 1, 42)),
                       ('byte_array_uset', (ARENA + 1, 0, 0, 42)),
                       ('box', (1, 0))]:
        try:
            call(machine(), 'lean_native_rt_' + name, *args)
        except UcError as error:
            if error.errno == UC_ERR_EXCEPTION:
                continue
            raise
        raise AssertionError(f'{name} accepted {args}')


def check_chain(offset, start, stop):
    rng = Random(offset + start)
    key, value = rng.randbytes(18), rng.randbytes(18)
    layer, tree, leaf, digit = rng.randrange(3), rng.getrandbits(64), 31, 35
    address = oracle.adrs(layer, tree, oracle.CHAIN, leaf, digit, 0xdeadbeef)
    expected = bytearray(rng.randbytes(SIZE))
    expected[offset:offset + 58] = key + address + value
    cpu = machine()
    cpu.mem_write(ARENA, bytes(expected))
    result = call(cpu, ENTRY, offset, 58, ARENA, start, stop)
    if result != ARENA:
        raise AssertionError(f'wrong returned buffer: {result:#x}')
    if start < stop:
        expected[offset + 36:offset + 40] = oracle.be32(stop - 1)
    expected[offset + 40:offset + 58] = oracle.chain(key, layer, tree, leaf, digit, value, start, stop)
    actual = cpu.mem_read(ARENA, SIZE)
    for index in range(400 if start < stop else 0, SIZE):
        if actual[index] != expected[index]:
            raise AssertionError(f'{offset=} {start=} {stop=} byte {index}: '
                                 f'{actual[index]:02x} != {expected[index]:02x}')
    print(f'PASS offset={offset} [{start}, {stop}): {actual[offset + 40:offset + 58].hex()}')


if __name__ == '__main__':
    check_traps()
    print('PASS four shim rejection cases')
    for case in [(400, 0, 0), (401, 15, 3), (400, 0, 1), (513, 7, 12),
                 (SIZE - 58, 0, 15), (999, 0x010203ff, 0x01020401),
                 (400, 0xfffffffe, 0xffffffff)]:
        check_chain(*case)
