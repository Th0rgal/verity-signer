"""End-to-end Unicorn replay from checked_entry through 24-round permute, squeeze, and randomizer staging."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

from unicorn import (Uc, riscv_const, UC_ARCH_RISCV, UC_HOOK_MEM_READ, UC_HOOK_MEM_WRITE,
                     UC_MEM_WRITE, UC_MODE_RISCV32, UC_PROT_EXEC, UC_PROT_READ, UC_PROT_WRITE)
from unicorn.riscv_const import (UC_RISCV_REG_A0, UC_RISCV_REG_PC, UC_RISCV_REG_RA,
                                 UC_RISCV_REG_S2, UC_RISCV_REG_SP)

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'scripts'))
sys.path.insert(0, str(ROOT / 'refs/lean-sphincs/evm'))
import sphincs as oracle
from check_randomizer_squeeze import DIGEST, ENTRY, PERMUTE, SQUEEZE
from check_rv32_scalar import load_table


START = 0x156aa
CAPTURED = 0x157d8
PERMUTE_RETURN = SQUEEZE
SQUEEZE_END = 0x15ef0
SELECT_DONE = 0x165d2
TRAP_PTR = 0x19526
TRAP_BOUNDS = 0x1952e
ARENA = 0x40000
SNAPSHOT = 0x60000
SP_TOP = 0x30000
SP_FRAME = SP_TOP - 128
SENTINEL = 0x20000
LIMIT = 340000


def map_elf(cpu, image):
    loads = load_table(image, byte_loader=False)
    report, = json.loads(subprocess.check_output([
        'llvm-readobj-18', '--elf-output-style=JSON', '--sections', '-'], input=image))
    sections = {row['Section']['Name']['Name']: row['Section'] for row in report['Sections']}
    text = sections['.text']
    rodata = sections['.rodata']
    if text['Address'] != 0x10000 or rodata['Address'] != 0x1a59c:
        raise ValueError('unexpected .text or .rodata address')
    text_span = (text['Size'] + 0xfff) & ~0xfff
    cpu.mem_map(text['Address'], text_span, UC_PROT_READ | UC_PROT_EXEC)
    cpu.mem_write(text['Address'], image[text['Offset']:text['Offset'] + text['Size']])
    ro_page = rodata['Address'] & ~0xfff
    cpu.mem_map(ro_page, 0x1000, UC_PROT_READ)
    cpu.mem_write(rodata['Address'], image[rodata['Offset']:rodata['Offset'] + rodata['Size']])
    if not any(flags == 5 and addr <= text['Address'] < text['Address'] + text['Size'] <= addr + length
               for addr, length, flags in ((a, l, f) for _, a, l, f in loads)):
        raise ValueError('.text not covered by RX PT_LOAD')


def expected_permuted_state(prf, pub_seed, message):
    hash_input = prf + pub_seed + oracle.FRAME + message
    block = hash_input + b'\x01' + bytes(6) + b'\x80'
    lanes = [int.from_bytes(block[8 * i:8 * i + 8], 'little') for i in range(17)] + [0] * 8
    permuted_lanes = oracle.keccak_f(lanes)
    return b''.join(lane.to_bytes(8, 'little') for lane in permuted_lanes)


def replay(elf):
    image = elf.read_bytes()
    if sha256(image).hexdigest() != DIGEST:
        raise ValueError('unexpected checked_entry ELF hash')

    cpu = Uc(UC_ARCH_RISCV, UC_MODE_RISCV32)
    map_elf(cpu, image)
    cpu.mem_map(SP_TOP - 0x1000, 0x1000, UC_PROT_READ | UC_PROT_WRITE)
    cpu.mem_map(ARENA, 0x10000, UC_PROT_READ | UC_PROT_WRITE)
    page = b'\x55' * 0x1000
    cpu.mem_map(SNAPSHOT, len(page), UC_PROT_READ | UC_PROT_WRITE)

    message = bytes(range(0xa0, 0xc4))
    pub = bytes(range(36)) + message
    pub_seed, root = pub[:18], pub[18:36]
    prf = bytes(range(0x4e, 0x6e))
    snapshot_expected = pub + page[len(pub):]

    arena_init = bytearray(b'\xff' * 0x10000)
    arena_init[432:450] = pub_seed
    arena_init[450:482] = prf
    arena_init[482:536] = pub[18:]

    exp_state = expected_permuted_state(prf, pub_seed, message)
    exp_r0 = oracle.keccak256(prf + pub_seed + oracle.FRAME + message)[:18]
    if exp_state[:18] != exp_r0:
        raise AssertionError('internal oracle mismatch between keccak_f and keccak256')
    exp_selected, _, _ = oracle.randomizer(pub_seed, root, 10, message, int.from_bytes(exp_r0, 'big'))

    reservations = (
        ((0, 0), (1, 0)),
        ((42, 43), (44, 43)),
        ((43, 42), (43, 44)),
        ((LIMIT - 2, LIMIT - 1), (LIMIT, LIMIT - 1)),
        ((LIMIT - 1, LIMIT - 2), (LIMIT - 1, LIMIT)),
    )

    cpu.ctl_exits_enabled(True)
    def set_exits(exits):
        for addr in exits:
            cpu.ctl_remove_cache(addr, addr + 4)
        cpu.ctl_set_exits(exits)
    squeeze_reads = []
    squeeze_writes = []
    recording = False

    def trace_mem(uc, access, address, size, value, user_data):
        if not recording:
            return
        if access == UC_MEM_WRITE:
            squeeze_writes.append((address, size, value))
        else:
            squeeze_reads.append((address, size))

    hook = cpu.hook_add(UC_HOOK_MEM_READ | UC_HOOK_MEM_WRITE, trace_mem)

    for journal, valid in reservations:
        cpu.mem_protect(SNAPSHOT, len(page), UC_PROT_READ | UC_PROT_WRITE)
        cpu.mem_write(ARENA, bytes(arena_init))
        cpu.mem_write(SNAPSHOT, page)
        cpu.mem_write(SP_TOP - 0x1000, b'\x5a' * 0x1000)

        cpu.reg_write(UC_RISCV_REG_SP, SP_TOP)
        cpu.reg_write(UC_RISCV_REG_RA, SENTINEL)
        for index, value in enumerate((ARENA, SNAPSHOT, len(message), 1, *journal, *valid)):
            cpu.reg_write(UC_RISCV_REG_A0 + index, value)

        # 1. Run from checked_entry (0x10010) through START (0x156aa) to snapshot capture (0x157d8)
        set_exits([START, TRAP_PTR, TRAP_BOUNDS])
        cpu.emu_start(ENTRY, 0, count=64)
        if cpu.reg_read(UC_RISCV_REG_PC) != START or cpu.reg_read(UC_RISCV_REG_SP) != SP_FRAME:
            raise AssertionError(f'journal={journal}: unexpected entry at START')

        set_exits([CAPTURED, TRAP_PTR, TRAP_BOUNDS])
        cpu.emu_start(START, 0, count=2000)
        if cpu.reg_read(UC_RISCV_REG_PC) != CAPTURED or cpu.reg_read(UC_RISCV_REG_SP) != SP_FRAME:
            raise AssertionError(f'journal={journal}: unexpected state at CAPTURED')
        if cpu.mem_read(SNAPSHOT, len(page)) != snapshot_expected:
            raise AssertionError(f'journal={journal}: wrong snapshot at CAPTURED')
        cpu.mem_protect(SNAPSHOT, len(page), UC_PROT_READ)

        # 2. Run staging, zeroing, absorption to l_LeanKey_Fast_permute (0x1003a)
        set_exits([PERMUTE, TRAP_PTR, TRAP_BOUNDS])
        cpu.emu_start(CAPTURED, 0, count=4000)
        if (cpu.reg_read(UC_RISCV_REG_PC), cpu.reg_read(UC_RISCV_REG_A0),
                cpu.reg_read(UC_RISCV_REG_RA), cpu.reg_read(UC_RISCV_REG_SP)) != (
                PERMUTE, ARENA, PERMUTE_RETURN, SP_FRAME):
            raise AssertionError(f'journal={journal}: unexpected registers at PERMUTE')

        # 3. Run full 24-round l_LeanKey_Fast_permute (0x1003a -> 0x15dd0)
        set_exits([PERMUTE_RETURN, TRAP_PTR, TRAP_BOUNDS])
        cpu.emu_start(PERMUTE, 0, count=500000)
        if (cpu.reg_read(UC_RISCV_REG_PC), cpu.reg_read(UC_RISCV_REG_A0),
                cpu.reg_read(UC_RISCV_REG_S2), cpu.reg_read(UC_RISCV_REG_SP)) != (
                PERMUTE_RETURN, ARENA, ARENA, SP_FRAME):
            raise AssertionError(f'journal={journal}: unexpected state at PERMUTE_RETURN')
        if bytes(cpu.mem_read(ARENA, 200)) != exp_state:
            raise AssertionError(f'journal={journal}: 24-round permute output mismatch')

        pre_squeeze_arena = bytes(cpu.mem_read(ARENA, 0x10000))
        pre_squeeze_stack = bytes(cpu.mem_read(SP_FRAME, 128))

        # 4. Run squeeze loop (0x15dd0 -> 0x15ef0) and trace every memory access
        squeeze_reads.clear()
        squeeze_writes.clear()
        recording = True
        set_exits([SQUEEZE_END, TRAP_PTR, TRAP_BOUNDS])
        cpu.emu_start(PERMUTE_RETURN, 0, count=2000)
        recording = False

        if (cpu.reg_read(UC_RISCV_REG_PC), cpu.reg_read(UC_RISCV_REG_A0),
                cpu.reg_read(UC_RISCV_REG_S2), cpu.reg_read(UC_RISCV_REG_SP)) != (
                SQUEEZE_END, ARENA, ARENA, SP_FRAME):
            raise AssertionError(f'journal={journal}: unexpected state at SQUEEZE_END')

        post_squeeze_arena = bytes(cpu.mem_read(ARENA, 0x10000))
        if post_squeeze_arena[700:718] != exp_r0:
            raise AssertionError(f'journal={journal}: squeezed R0 mismatch')
        if post_squeeze_arena[:700] != pre_squeeze_arena[:700] or post_squeeze_arena[718:] != pre_squeeze_arena[718:]:
            raise AssertionError(f'journal={journal}: squeeze modified memory outside arena[700..718)')
        if bytes(cpu.mem_read(SP_FRAME, 128)) != pre_squeeze_stack:
            raise AssertionError(f'journal={journal}: squeeze modified caller stack frame')
        if cpu.mem_read(SNAPSHOT, len(page)) != snapshot_expected or post_squeeze_arena[646] != 0:
            raise AssertionError(f'journal={journal}: snapshot or status byte corrupted')
        if not all(ARENA <= addr < ARENA + 24 and size == 1 for addr, size in squeeze_reads):
            raise AssertionError(f'journal={journal}: unexpected squeeze read outside [0x40000, 0x40018)')
        if [(addr - ARENA, size, val) for addr, size, val in squeeze_writes] != [
                (700 + i, 1, exp_r0[i]) for i in range(18)]:
            raise AssertionError(f'journal={journal}: unexpected squeeze writes')

        # 5. Continue through second permute + selectF staging to signature randomizer copy (0x165d2)
        set_exits([SELECT_DONE, TRAP_PTR, TRAP_BOUNDS])
        cpu.emu_start(SQUEEZE_END, 0, count=100000000)
        if cpu.reg_read(UC_RISCV_REG_PC) != SELECT_DONE or cpu.reg_read(UC_RISCV_REG_SP) != SP_FRAME:
            raise AssertionError(f'journal={journal}: unexpected state at SELECT_DONE')
        if bytes(cpu.mem_read(ARENA + 23000, 18)) != exp_selected:
            raise AssertionError(f'journal={journal}: selected signature randomizer mismatch')
        if cpu.mem_read(SNAPSHOT, len(page)) != snapshot_expected or cpu.mem_read(ARENA + 646, 1) != b'\x00':
            raise AssertionError(f'journal={journal}: snapshot or status changed in selectF')

    cpu.hook_del(hook)

    # Negative check: pointer mismatch at 0x15dd0 routes to 0x19526
    set_exits([TRAP_PTR, SQUEEZE_END])
    cpu.reg_write(UC_RISCV_REG_A0, ARENA)
    cpu.reg_write(UC_RISCV_REG_S2, ARENA + 4)
    cpu.emu_start(PERMUTE_RETURN, 0, count=8)
    if cpu.reg_read(UC_RISCV_REG_PC) != TRAP_PTR:
        raise AssertionError('expected pointer guard trap at 0x19526')

    print(f'PASS randomizer squeeze E2E: {len(reservations)} reservations, full 24-round permute '
          f'0x1003a->0x15dd0, squeeze 0x15dd0->0x15ef0 (R0={exp_r0.hex()}), '
          f'selected R={exp_selected.hex()} at 0x165d2, read-only snapshot & SP preserved')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('elf', type=Path)
    replay(parser.parse_args().elf)
