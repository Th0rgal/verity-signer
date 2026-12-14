"""Check pinned RV32 journal coherence, recovery, admission, message and reservation readback."""

import argparse
from hashlib import sha256
from itertools import product
from pathlib import Path
import sys

from unicorn import (Uc, UC_ARCH_RISCV, UC_HOOK_MEM_READ, UC_HOOK_MEM_WRITE,
                     UC_MEM_READ, UC_MODE_RISCV32)
from unicorn.riscv_const import (UC_RISCV_REG_A0, UC_RISCV_REG_A1, UC_RISCV_REG_A2,
                                UC_RISCV_REG_A3, UC_RISCV_REG_A4, UC_RISCV_REG_A5,
                                UC_RISCV_REG_A6, UC_RISCV_REG_PC, UC_RISCV_REG_S1)

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'scripts'))
from check_checked_entry import DIGEST
from check_rv32_scalar import load_table


START, REJECT, RECOVER, ACCEPT = 0x156aa, 0x156d0, 0x1571c, 0x1573c
MATCH, RESERVED, MESSAGE = 0x15768, 0x15784, 0x401f4
LIMIT, MASK = 340000, 0xffffffff


def coherent(left, right):
    return (left <= LIMIT and right <= LIMIT and
            (left == right == 0 or (left + 1) & MASK == right or (right + 1) & MASK == left))


def replay(elf):
    image = elf.read_bytes()
    if sha256(image).hexdigest() != DIGEST:
        raise ValueError('unexpected checked_entry ELF hash')
    loads = list(load_table(image, byte_loader=False))
    cpu = Uc(UC_ARCH_RISCV, UC_MODE_RISCV32)
    cpu.mem_map(START & ~0xfff, 0x1000)
    for start, end in ((START, REJECT), (RECOVER, RESERVED)):
        offset, = (base + start - address for base, address, length, flags in loads
                   if flags == 5 and address <= start < end <= address + length)
        cpu.mem_write(start, image[offset:offset + end - start])
    cpu.ctl_exits_enabled(True)
    cpu.ctl_set_exits([RECOVER, REJECT])

    words = (0, 1, 2, 42, 43, LIMIT - 2, LIMIT - 1, LIMIT, LIMIT + 1, 0x80000000, MASK - 1, MASK)
    for left, right in product(words, repeat=2):
        cpu.reg_write(UC_RISCV_REG_A2, left)
        cpu.reg_write(UC_RISCV_REG_A3, right)
        cpu.emu_start(START, 0, count=16)
        actual = cpu.reg_read(UC_RISCV_REG_PC)
        expected = RECOVER if coherent(left, right) else REJECT
        if actual != expected:
            raise AssertionError(f'a2={left}, a3={right}: expected PC {expected:#x}, got {actual:#x}')
    print(f'PASS journal branch: {len(words) ** 2} pairs')

    cpu.ctl_set_exits([ACCEPT, REJECT])
    lengths = (0, 35, 36, 37, 0x10024, MASK)
    presses = (0, 1, 2, 0x101, MASK)
    for left, right, length, press in product(words, words, lengths, presses):
        cpu.reg_write(UC_RISCV_REG_A0, length)
        cpu.reg_write(UC_RISCV_REG_A1, press)
        cpu.reg_write(UC_RISCV_REG_A2, left)
        cpu.reg_write(UC_RISCV_REG_A3, right)
        cpu.reg_write(UC_RISCV_REG_A6, MASK)
        cpu.emu_start(START, 0, count=32)
        recovered = max(left, right) if coherent(left, right) else MASK
        admitted = length == 36 and press == 1 and recovered < LIMIT
        expected = (ACCEPT if admitted else REJECT, recovered)
        actual = (cpu.reg_read(UC_RISCV_REG_PC), cpu.reg_read(UC_RISCV_REG_A6))
        if actual != expected:
            raise AssertionError(f'a2={left}, a3={right}, length={length}, press={press}: '
                                 f'expected PC={expected[0]:#x}, a6={recovered}; '
                                 f'got PC={actual[0]:#x}, a6={actual[1]}')
    print(f'PASS combined journal admission: {len(words) ** 2 * len(lengths) * len(presses)} cases')

    cpu.ctl_set_exits([MATCH, REJECT])
    cpu.mem_map(MESSAGE & ~0xfff, 0x1000)
    message = bytes(range(0xa0, 0xc4))
    reads = [(UC_MEM_READ, MESSAGE + index, 1) for index in range(len(message))]
    accesses = []

    def trace_access(uc, access, address, size, value, data):
        accesses.append((access, address, size))

    cpu.hook_add(UC_HOOK_MEM_READ | UC_HOOK_MEM_WRITE, trace_access)
    for mismatch in (None, *range(len(message))):
        request = bytearray(message)
        if mismatch is not None:
            request[mismatch] ^= 1
        cpu.mem_write(MESSAGE, bytes(request))
        cpu.reg_write(UC_RISCV_REG_A0, len(request))
        cpu.reg_write(UC_RISCV_REG_A1, 1)
        cpu.reg_write(UC_RISCV_REG_A2, 42)
        cpu.reg_write(UC_RISCV_REG_A3, 43)
        cpu.reg_write(UC_RISCV_REG_A6, MASK)
        accesses.clear()
        cpu.emu_start(START, 0, count=320)
        expected_pc = MATCH if mismatch is None else REJECT
        expected_reads = reads if mismatch is None else reads[:mismatch + 1]
        actual = (cpu.reg_read(UC_RISCV_REG_PC), cpu.reg_read(UC_RISCV_REG_A6), accesses)
        if actual != (expected_pc, 43, expected_reads):
            raise AssertionError(f'mismatch={mismatch}: expected PC={expected_pc:#x}, a6=43, '
                                 f'accesses={expected_reads}; got PC={actual[0]:#x}, '
                                 f'a6={actual[1]}, accesses={accesses}')
    print(f'PASS message comparison: {len(message)} first mismatches and one match, no writes')

    cpu.ctl_set_exits([RESERVED, REJECT])
    cpu.mem_write(MESSAGE, message)

    def check_readback(start, journal, readback, recovered, expected_pc):
        cpu.reg_write(UC_RISCV_REG_A0, len(message))
        cpu.reg_write(UC_RISCV_REG_A1, 1)
        cpu.reg_write(UC_RISCV_REG_A2, journal[0])
        cpu.reg_write(UC_RISCV_REG_A3, journal[1])
        cpu.reg_write(UC_RISCV_REG_A4, readback[0])
        cpu.reg_write(UC_RISCV_REG_A5, readback[1])
        cpu.reg_write(UC_RISCV_REG_A6, MASK)
        accesses.clear()
        cpu.emu_start(start, 0, count=352)
        expected = (expected_pc, recovered, (recovered + 1) & MASK, reads if start == START else [])
        actual = (cpu.reg_read(UC_RISCV_REG_PC), cpu.reg_read(UC_RISCV_REG_A6),
                  cpu.reg_read(UC_RISCV_REG_S1), accesses)
        if actual != expected:
            raise AssertionError(f'start={start:#x}, journal={journal}, readback={readback}: '
                                 f'expected {expected}, got {actual}')

    reservations = (
        ((0, 0), (1, 0)),
        ((42, 43), (44, 43)),
        ((43, 42), (43, 44)),
        ((LIMIT - 2, LIMIT - 1), (LIMIT, LIMIT - 1)),
        ((LIMIT - 1, LIMIT - 2), (LIMIT - 1, LIMIT)),
    )
    for journal, valid in reservations:
        recovered = max(journal)
        check_readback(START, journal, valid, recovered, RESERVED)
        for invalid in (journal, valid[::-1], (valid[0] ^ 1, valid[1]), (valid[0], valid[1] ^ 1)):
            check_readback(START, journal, invalid, recovered, REJECT)
    check_readback(MATCH, (MASK - 1, MASK), (0, MASK), MASK, REJECT)
    print(f'PASS reservation readback: {len(reservations)} journals, stale, swapped, '
          'both words corrupted independently and direct wrap rejection')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('elf', type=Path)
    replay(parser.parse_args().elf)
