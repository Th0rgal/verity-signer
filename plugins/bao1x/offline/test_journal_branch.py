"""Compare the pinned RV32 journal branch with LeanKey.Fast.Journal.coherent."""

import argparse
from hashlib import sha256
from itertools import product
from pathlib import Path
import sys

from unicorn import Uc, UC_ARCH_RISCV, UC_MODE_RISCV32
from unicorn.riscv_const import UC_RISCV_REG_A2, UC_RISCV_REG_A3, UC_RISCV_REG_PC

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'scripts'))
from check_checked_entry import DIGEST
from check_rv32_scalar import load_table


START, REJECT, ACCEPT = 0x156aa, 0x156d0, 0x1571c
LIMIT, MASK = 340000, 0xffffffff


def coherent(left, right):
    return (left <= LIMIT and right <= LIMIT and
            (left == right == 0 or (left + 1) & MASK == right or (right + 1) & MASK == left))


def replay(elf):
    image = elf.read_bytes()
    if sha256(image).hexdigest() != DIGEST:
        raise ValueError('unexpected checked_entry ELF hash')
    offset, = (base + START - address for base, address, length, flags in load_table(image, byte_loader=False)
               if flags == 5 and address <= START < REJECT <= address + length)
    cpu = Uc(UC_ARCH_RISCV, UC_MODE_RISCV32)
    cpu.mem_map(START & ~0xfff, 0x1000)
    cpu.mem_write(START, image[offset:offset + REJECT - START])
    cpu.ctl_exits_enabled(True)
    cpu.ctl_set_exits([ACCEPT, REJECT])

    words = (0, 1, 2, 42, 43, LIMIT - 2, LIMIT - 1, LIMIT, LIMIT + 1, 0x80000000, MASK - 1, MASK)
    for left, right in product(words, repeat=2):
        cpu.reg_write(UC_RISCV_REG_A2, left)
        cpu.reg_write(UC_RISCV_REG_A3, right)
        cpu.emu_start(START, 0, count=16)
        actual = cpu.reg_read(UC_RISCV_REG_PC)
        expected = ACCEPT if coherent(left, right) else REJECT
        if actual != expected:
            raise AssertionError(f'a2={left}, a3={right}: expected PC {expected:#x}, got {actual:#x}')
    print(f'PASS journal branch: {len(words) ** 2} pairs')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('elf', type=Path)
    replay(parser.parse_args().elf)
