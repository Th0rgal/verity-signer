"""Check pinned RV32 journal admission through the first randomizer permutation entry."""

import argparse
from hashlib import sha256
from itertools import product
from pathlib import Path
import sys

from unicorn import (Uc, riscv_const, UC_ARCH_RISCV, UC_HOOK_MEM_READ, UC_HOOK_MEM_WRITE,
                     UC_MEM_READ, UC_MEM_WRITE, UC_MODE_RISCV32, UC_PROT_READ, UC_PROT_WRITE)
from unicorn.riscv_const import (UC_RISCV_REG_A0, UC_RISCV_REG_A1, UC_RISCV_REG_A2,
                                UC_RISCV_REG_A3, UC_RISCV_REG_A4, UC_RISCV_REG_A5,
                                UC_RISCV_REG_A6, UC_RISCV_REG_PC, UC_RISCV_REG_S1)

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'scripts'))
from check_checked_entry import DIGEST, ENTRY, FILL, FILL_SIZE, SIZE, TARGET
from check_rv32_scalar import load_table


START, REJECT, RECOVER, ACCEPT = 0x156aa, 0x156d0, 0x1571c, 0x1573c
MATCH, RESERVED, MESSAGE = 0x15768, 0x15784, 0x401f4
CAPTURED, ARENA, SNAPSHOT = 0x157d8, 0x40000, 0x60000
PREFIX_END, STAGED, STAGING_END = 0x158d4, 0x15a80, 0x15a84
HASH_INPUT_READY, ZERO_RETURN = 0x15c48, 0x15c54
PERMUTE, PERMUTE_RETURN = 0x1003a, 0x15dd0
STATE_SIZE = 200
CONTEXT = b'leanSPHINCS:n18:h5.5.18:k16a10w16v36T340'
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
    for address in (ENTRY, TARGET, FILL):
        cpu.mem_map(address & ~0xfff, 0x1000)
    for start, end in ((0x10000, ENTRY + SIZE), (TARGET, PERMUTE_RETURN), (FILL, FILL + FILL_SIZE)):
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
    cpu.mem_map(ARENA, 0x10000)
    message = bytes(range(0xa0, 0xc4))
    reads = [(UC_MEM_READ, MESSAGE + index, 1) for index in range(len(message))]
    accesses = []

    def trace_access(uc, access, address, size, value, data):
        if access == UC_MEM_WRITE:
            accesses.append((access, address, size, value))
        else:
            accesses.append((access, address, size))

    trace = cpu.hook_add(UC_HOOK_MEM_READ | UC_HOOK_MEM_WRITE, trace_access)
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

    def run_readback(start, journal, readback, count):
        cpu.reg_write(UC_RISCV_REG_A0, len(message))
        cpu.reg_write(UC_RISCV_REG_A1, 1)
        cpu.reg_write(UC_RISCV_REG_A2, journal[0])
        cpu.reg_write(UC_RISCV_REG_A3, journal[1])
        cpu.reg_write(UC_RISCV_REG_A4, readback[0])
        cpu.reg_write(UC_RISCV_REG_A5, readback[1])
        cpu.reg_write(UC_RISCV_REG_A6, MASK)
        accesses.clear()
        cpu.emu_start(start, 0, count=count)

    def check_readback(start, journal, readback, recovered, expected_pc):
        run_readback(start, journal, readback, 352)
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

    page = b'\x55' * 0x1000
    cpu.mem_map(SNAPSHOT, len(page), UC_PROT_READ | UC_PROT_WRITE)
    public = bytes(range(36)) + message
    snapshot = public + page[len(public):]
    arena = bytearray(b'\xff' * 0x10000)
    arena[432:450] = public[:18]
    randomizer = bytes(range(0x40, 0x60))
    arena[450:482] = randomizer
    arena[482:536] = public[18:]
    expected_accesses = reads.copy()
    for index, offset in enumerate((*range(432, 450), *range(482, 536))):
        expected_accesses.append((UC_MEM_READ, ARENA + offset, 1))
        expected_accesses.append((UC_MEM_WRITE, SNAPSHOT + index, 1, public[index]))
    frame = bytes((0, len(CONTEXT))) + CONTEXT
    prefix = frame[:37]
    stores = [(UC_MEM_WRITE, ARENA + 0x286, 1, 0)]
    stores.extend((UC_MEM_WRITE, ARENA + 0x218 + index, 1, value)
                  for index, value in enumerate(prefix))
    framed = arena.copy()
    framed[0x286] = 0
    framed[0x218:0x23d] = prefix
    payload = randomizer + public[:18]
    staged = framed.copy()
    staged[0x23d:0x242] = CONTEXT[35:]
    staged[0x2bc:0x2ee] = payload
    loads = [(UC_MEM_READ, ARENA + offset, 1)
             for offset in (*range(450, 482), *range(432, 450))]
    writes = [(UC_MEM_WRITE, ARENA + 0x2bc + index, 1, value)
              for index, value in enumerate(payload)]
    suffix = [(UC_MEM_WRITE, ARENA + 0x23d + index, 1, value)
              for index, value in enumerate(CONTEXT[35:])]
    staging = [loads[0], suffix[0]]
    for index in range(0, 44, 4):
        staging.extend((loads[index + 1], loads[index + 2], writes[index], loads[index + 3],
                        writes[index + 1], writes[index + 2], loads[index + 4], writes[index + 3]))
    staging.extend((loads[45], loads[46], *writes[44:47], loads[47], loads[48],
                    *suffix[1:3], writes[47], writes[48], loads[49], *suffix[3:], writes[49]))
    padded = staged.copy()
    padded[0x2ee] = 0
    frame_writes = [(UC_MEM_WRITE, ARENA + 0x2ee + index, 1, value)
                    for index, value in enumerate(frame)]
    padded_accesses = staging + frame_writes[:1]
    hash_accesses = staging + frame_writes
    for index in range(0, len(message), 4):
        hash_accesses.extend(reads[index:index + 4])
        hash_accesses.extend((UC_MEM_WRITE, ARENA + 0x318 + offset, 1, message[offset])
                             for offset in range(index, index + 4))
    hash_input = payload + frame + message
    complete = framed.copy()
    complete[0x218:0x242] = frame
    complete[0x2bc:0x33c] = hash_input
    zeroed = complete.copy()
    zeroed[:STATE_SIZE] = bytes(STATE_SIZE)
    zero_stores = [(UC_MEM_WRITE, ARENA + index, 1, 0) for index in range(STATE_SIZE)]
    block = hash_input + b'\x01' + bytes(6) + b'\x80'
    state = block + bytes(STATE_SIZE - len(block))
    absorb_accesses = []
    for lane in range(0, len(block), 8):
        if lane < len(hash_input):
            absorb_accesses.extend((UC_MEM_READ, ARENA + 0x2bc + lane + index, 1)
                                   for index in range(8))
        absorb_accesses.extend((UC_MEM_READ, ARENA + lane + index, 1)
                               for index in (1, 0, 2, 3, 5, 4, 6, 7))
        absorb_accesses.extend((UC_MEM_WRITE, ARENA + index, 1, block[index])
                               for index in range(lane, lane + 8))
    registers = [getattr(riscv_const, f'UC_RISCV_REG_X{index}') for index in range(1, 32)]
    sp = 0x30000 - 128
    for journal, valid in reservations:
        cpu.ctl_set_exits([CAPTURED, REJECT])
        cpu.reg_write(riscv_const.UC_RISCV_REG_SP, sp)
        cpu.mem_write(ARENA, bytes(arena))
        cpu.mem_write(SNAPSHOT, page)
        run_readback(START, journal, valid, 1400)
        actual = (cpu.reg_read(UC_RISCV_REG_PC), cpu.reg_read(UC_RISCV_REG_A6))
        if actual != (CAPTURED, max(journal)):
            raise AssertionError(f'journal={journal}: unexpected snapshot PC and a6: {actual}')
        if accesses != expected_accesses:
            raise AssertionError(f'journal={journal}: unexpected snapshot accesses: {accesses}')
        if cpu.mem_read(ARENA, len(arena)) != arena:
            raise AssertionError(f'journal={journal}: snapshot changed arena')
        if cpu.mem_read(SNAPSHOT, len(page)) != snapshot:
            raise AssertionError(f'journal={journal}: wrong public snapshot or changed exterior')
        cpu.mem_protect(SNAPSHOT, len(page), UC_PROT_READ)
        cpu.ctl_set_exits([PREFIX_END, REJECT])
        accesses.clear()
        cpu.emu_start(CAPTURED, 0, count=63)
        actual = (cpu.reg_read(UC_RISCV_REG_PC), cpu.reg_read(riscv_const.UC_RISCV_REG_SP))
        if actual != (PREFIX_END, sp):
            raise AssertionError(f'journal={journal}: unexpected prefix PC and SP: {actual}')
        if accesses != stores:
            raise AssertionError(f'journal={journal}: unexpected prefix accesses: {accesses}')
        if cpu.mem_read(ARENA, len(arena)) != framed:
            raise AssertionError(f'journal={journal}: incorrect arena after frame prefix')
        if cpu.mem_read(SNAPSHOT, len(page)) != snapshot:
            raise AssertionError(f'journal={journal}: frame prefix changed snapshot')
        accesses.clear()
        for start, end, events, memory in ((PREFIX_END, STAGED, staging, staged),
                                           (STAGED, STAGING_END, padded_accesses, padded),
                                           (STAGING_END, HASH_INPUT_READY, hash_accesses, complete)):
            cpu.ctl_set_exits([end, REJECT])
            cpu.emu_start(start, 0, count=(end - start) // 4)
            actual = (cpu.reg_read(UC_RISCV_REG_PC), cpu.reg_read(riscv_const.UC_RISCV_REG_SP))
            if actual != (end, sp):
                raise AssertionError(f'journal={journal}: unexpected staging PC and SP: {actual}')
            if accesses != events:
                raise AssertionError(f'journal={journal}: unexpected staging accesses: {accesses}')
            if end == HASH_INPUT_READY and cpu.mem_read(ARENA + 0x2bc, 128) != hash_input:
                raise AssertionError(f'journal={journal}: incorrect randomizer hash input')
            if cpu.mem_read(ARENA, len(arena)) != memory:
                raise AssertionError(f'journal={journal}: incorrect staged arena at {end:#x}')
            if cpu.mem_read(SNAPSHOT, len(page)) != snapshot:
                raise AssertionError(f'journal={journal}: staging changed snapshot at {end:#x}')
        if not all(cpu.mem_read(ARENA, STATE_SIZE)):
            raise AssertionError(f'journal={journal}: zero byte before state fill')
        expected_regs = {reg: cpu.reg_read(reg) for reg in registers}
        expected_regs.update({riscv_const.UC_RISCV_REG_RA: ZERO_RETURN,
                              riscv_const.UC_RISCV_REG_SP: sp, riscv_const.UC_RISCV_REG_S9: ARENA,
                              UC_RISCV_REG_A0: ARENA, UC_RISCV_REG_A1: 0, UC_RISCV_REG_A2: STATE_SIZE})
        accesses.clear()
        for start, end, count, events, memory in (
                (HASH_INPUT_READY, FILL, 4, [], complete),
                (FILL, ZERO_RETURN, 10 + 4 * STATE_SIZE, zero_stores, zeroed)):
            if start == FILL:
                expected_regs.update({UC_RISCV_REG_A2: 0, UC_RISCV_REG_A3: ARENA + STATE_SIZE,
                                      UC_RISCV_REG_A4: len(arena)})
            cpu.ctl_set_exits([end, REJECT])
            cpu.emu_start(start, 0, count=count)
            for reg, expected in {**expected_regs, UC_RISCV_REG_PC: end}.items():
                actual = cpu.reg_read(reg)
                if actual != expected:
                    raise AssertionError(f'journal={journal}: at {end:#x} register {reg} '
                                         f'expected {expected:#x}, got {actual:#x}')
            if accesses != events:
                raise AssertionError(f'journal={journal}: unexpected fill accesses: {accesses}')
            if cpu.mem_read(ARENA, len(arena)) != memory:
                raise AssertionError(f'journal={journal}: incorrect fill arena at {end:#x}')
            if cpu.mem_read(SNAPSHOT, len(page)) != snapshot:
                raise AssertionError(f'journal={journal}: fill changed snapshot at {end:#x}')
        accesses.clear()
        cpu.ctl_set_exits([PERMUTE, REJECT])
        cpu.emu_start(ZERO_RETURN, 0, count=1600)
        for reg, expected in ((UC_RISCV_REG_PC, PERMUTE), (UC_RISCV_REG_A0, ARENA),
                              (riscv_const.UC_RISCV_REG_RA, PERMUTE_RETURN),
                              (riscv_const.UC_RISCV_REG_SP, sp)):
            actual = cpu.reg_read(reg)
            if actual != expected:
                raise AssertionError(f'journal={journal}: permute register {reg} '
                                     f'expected {expected:#x}, got {actual:#x}')
        if accesses != absorb_accesses:
            raise AssertionError(f'journal={journal}: unexpected absorb accesses: {accesses}')
        if cpu.mem_read(ARENA, STATE_SIZE) != state:
            raise AssertionError(f'journal={journal}: incorrect first permutation state')
        if cpu.mem_read(ARENA + STATE_SIZE, len(arena) - STATE_SIZE) != complete[STATE_SIZE:]:
            raise AssertionError(f'journal={journal}: absorb changed state exterior')
        if cpu.mem_read(SNAPSHOT, len(page)) != snapshot:
            raise AssertionError(f'journal={journal}: absorb changed snapshot')
        cpu.mem_protect(SNAPSHOT, len(page), UC_PROT_READ | UC_PROT_WRITE)
    print(f'PASS combined snapshot: {len(reservations)} reservations, exact loads and writes, '
          '72 distinct public bytes, unchanged arena and exterior')
    print(f'PASS frame prefix: {len(reservations)} reservations, 63 instructions, 38 byte stores, '
          'exact arena, unchanged read-only snapshot and SP, next PC 0x158d4')
    print(f'PASS randomizer input staging: {len(reservations)} reservations, 50 reads and '
          '56 interleaved byte stores, exact arena, unchanged read-only snapshot and SP '
          'at 0x15a80 and 0x15a84')
    print(f'PASS randomizer hash input: {len(reservations)} reservations, 42 frame stores, '
          '36 message loads and stores in groups of four, exact 128 bytes and arena, '
          'unchanged read-only snapshot and SP at 0x15c48')
    print(f'PASS state zeroing: {len(reservations)} reservations, 200 sequential byte stores, '
          'exact registers and arena, unchanged read-only snapshot, return PC 0x15c54')
    print(f'PASS first permute entry: {len(reservations)} reservations, 264 byte reads and '
          '136 byte stores, exact 200-byte state and argument, unchanged exterior, snapshot '
          'and SP at 0x1003a')
    cpu.hook_del(trace)
    replay_rejections(cpu, arena, page)


def replay_rejections(cpu, arena, page):
    sentinel, sp = 0x20000, 0x30000
    cpu.mem_map(sentinel, 0x1000)
    cpu.ctl_set_exits([sentinel, RESERVED])
    guard = b'\x5a' * 0x1000
    guards = (ARENA - len(guard), ARENA + len(arena), SNAPSHOT - len(guard), SNAPSHOT + len(page))
    for address in guards:
        cpu.mem_map(address, len(guard))
        cpu.mem_write(address, guard)
    cpu.mem_map(sp - len(guard), 2 * len(guard))
    saved = {getattr(riscv_const, f'UC_RISCV_REG_S{index}'): 0xabc00000 + index
             for index in range(12)}
    saved.update({riscv_const.UC_RISCV_REG_SP: sp, riscv_const.UC_RISCV_REG_RA: sentinel})
    expected = bytearray(len(arena))
    expected[0x286] = 1
    cases = (
        ('journal', 36, (42, 42), (44, 43)),
        ('length', 35, (42, 43), (44, 43)),
        ('message', 36, (42, 43), (44, 43)),
        ('readback', 36, (42, 43), (42, 43)),
    )
    for name, length, journal, readback in cases:
        initial = arena.copy()
        if name == 'message':
            initial[MESSAGE - ARENA + 35] ^= 1
        cpu.mem_write(ARENA, bytes(initial))
        cpu.mem_write(SNAPSHOT, page)
        cpu.mem_write(sp - len(guard), guard * 2)
        for reg, value in saved.items():
            cpu.reg_write(reg, value)
        for index, value in enumerate((ARENA, SNAPSHOT, length, 1, *journal, *readback)):
            cpu.reg_write(getattr(riscv_const, f'UC_RISCV_REG_A{index}'), value)
        cpu.emu_start(ENTRY, 0, count=4 * len(arena) + 512)
        for reg, value in {**saved, UC_RISCV_REG_PC: sentinel, UC_RISCV_REG_A0: ARENA}.items():
            actual = cpu.reg_read(reg)
            if actual != value:
                raise AssertionError(f'{name}: register {reg} expected {value:#x}, got {actual:#x}')
        if cpu.mem_read(ARENA, len(arena)) != expected:
            raise AssertionError(f'{name}: incorrect rejection fill or marker')
        if cpu.mem_read(SNAPSHOT, len(page)) != page:
            raise AssertionError(f'{name}: snapshot changed')
        for address in guards:
            if cpu.mem_read(address, len(guard)) != guard:
                raise AssertionError(f'{name}: guard changed at {address:#x}')
        if (cpu.mem_read(sp - len(guard), len(guard) - 128) != guard[:-128] or
                cpu.mem_read(sp, len(guard)) != guard):
            raise AssertionError(f'{name}: write outside stack frame')
    print(f'PASS checked_entry rejection returns: {len(cases)} cases, restored sp/ra/s0-s11, '
          'arena pointer, exact fill and marker, unchanged snapshot and guards')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('elf', type=Path)
    replay(parser.parse_args().elf)
