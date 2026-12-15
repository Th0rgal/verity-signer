"""Exercise the fixed-snapshot C entry points directly with the RV32 ILP32 ABI."""

from pathlib import Path

from unicorn import (Uc, UC_ARCH_RISCV, UC_MODE_RISCV32, UC_HOOK_BLOCK, UC_HOOK_INTR, UC_HOOK_MEM_READ,
                     UC_HOOK_MEM_WRITE, UC_MEM_READ, UC_MEM_WRITE, UC_PROT_READ,
                     UC_PROT_WRITE, UC_PROT_EXEC)
from unicorn.riscv_const import (UC_RISCV_REG_A0, UC_RISCV_REG_A1, UC_RISCV_REG_A2,
                                 UC_RISCV_REG_A3, UC_RISCV_REG_PC, UC_RISCV_REG_RA)

TEXT = 0x10000
RETURN = 0x10ffc
BASES = {'arena': 0x40000, 'snapshot': 0x60000}
IMAGE = Path('guard.bin').read_bytes()
PREFIX = 'lean_native_rt_byte_array_'
VALUE = 0x5a


def load_symbols():
    symbols = {}
    for line in Path('guard.nm').read_text().splitlines():
        address, kind, name = line.split()
        if kind == 't' and name.startswith('.LBB'):
            continue
        if (kind, name) in [('T', PREFIX + 'uget'), ('T', PREFIX + 'uset')]:
            if not TEXT <= int(address, 16) < TEXT + len(IMAGE):
                raise ValueError(line)
        elif kind != 'A' or BASES.get(name) != int(address, 16):
            raise ValueError(line)
        if name in symbols:
            raise ValueError(line)
        symbols[name] = int(address, 16)
    if len(symbols) != 4:
        raise ValueError(symbols)
    return symbols


def check(entry, operation, base, index, legal):
    label = f'{operation}({base:#x}, {index:#x})'
    cpu = Uc(UC_ARCH_RISCV, UC_MODE_RISCV32)
    cpu.mem_map(TEXT, 4096, UC_PROT_READ | UC_PROT_EXEC)
    cpu.mem_write(TEXT, IMAGE)
    for pointer, size in [(BASES['arena'], 0x11000), (BASES['snapshot'], 0x1000)]:
        cpu.mem_map(pointer, size, UC_PROT_READ | UC_PROT_WRITE)
        cpu.mem_write(pointer, b'\xa5' * size)
    cpu.reg_write(UC_RISCV_REG_RA, RETURN)
    cpu.reg_write(UC_RISCV_REG_A0, base)
    cpu.reg_write(UC_RISCV_REG_A1, index & 0xffffffff)
    cpu.reg_write(UC_RISCV_REG_A2, index >> 32)
    cpu.reg_write(UC_RISCV_REG_A3, VALUE)
    accesses = []
    traps = []
    trace = []

    def block(machine, address, size, data):
        trace.append(address)

    def access(machine, kind, address, size, value, data):
        accesses.append((kind, address, size))

    def trap(machine, cause, data):
        traps.append(cause)
        machine.emu_stop()

    cpu.hook_add(UC_HOOK_BLOCK, block)
    cpu.hook_add(UC_HOOK_MEM_READ | UC_HOOK_MEM_WRITE, access)
    cpu.hook_add(UC_HOOK_INTR, trap)
    cpu.emu_start(entry, RETURN, count=64)
    if not legal:
        if traps != [2] or trace[-1] not in UNIMP or accesses:
            raise AssertionError(f'{label}: expected illegal instruction before access, {traps=} {accesses=} {trace=}')
        return
    address = base + index
    write = operation == 'uset'
    expected = [(UC_MEM_WRITE if write else UC_MEM_READ, address, 1)]
    if (traps or cpu.reg_read(UC_RISCV_REG_PC) != RETURN or accesses != expected
            or cpu.reg_read(UC_RISCV_REG_A0) != (base if write else 0xa5)
            or cpu.mem_read(address, 1)[0] != (VALUE if write else 0xa5)):
        raise AssertionError(f'{label}: incorrect legal access, {traps=} {accesses=}')


symbols = load_symbols()
UNIMP = {int(line.split(':')[0], 16) for line in Path('guard.dis').read_text().splitlines()
         if line.rstrip().endswith('unimp')}
for operation in ('uget', 'uset'):
    entry = symbols[PREFIX + operation]
    for name, length in [('snapshot', 72), ('arena', 65536)]:
        base = symbols[name]
        for index in (0, length - 1):
            check(entry, operation, base, index, True)
        check(entry, operation, base, length, False)
        check(entry, operation, base, 1 << 32, False)
        check(entry, operation, base + 1, 0, False)
print('PASS RV32 fixed snapshot and arena: uget/uset, 8 legal boundaries, 12 traps before access')
