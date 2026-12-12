from pathlib import Path

from unicorn import Uc, UC_ARCH_RISCV, UC_MODE_RISCV32, UC_HOOK_MEM_WRITE
from unicorn.riscv_const import UC_RISCV_REG_SP

symbols = {name: int(address, 16) for address, kind, name in
           map(str.split, Path('trap.nm').read_text().splitlines()) if kind in ('T', 'A')}
entry = symbols['_trap_reset']
arena = symbols['arena']
reset = 0x40040080
if entry % 64:
    raise AssertionError('misaligned trap vector')
cpu = Uc(UC_ARCH_RISCV, UC_MODE_RISCV32)
cpu.mem_map(0x10000, 4096)
cpu.mem_write(0x10000, Path('trap.bin').read_bytes())
cpu.mem_map(0x40000, 0x11000)
cpu.mem_write(arena - 1, b'\xa5' * 65538)
cpu.mem_map(reset & ~4095, 4096)
cpu.reg_write(UC_RISCV_REG_SP, 0xffffffff)
observed = []


def reset_store(machine, access, address, size, value, data):
    if size != 4 or value != 0x55aa or machine.mem_read(arena - 1, 65538) != b'\xa5' + bytes(65536) + b'\xa5':
        raise AssertionError('wrong reset or incomplete arena cleanup')
    observed.append(value)
    machine.emu_stop()


cpu.hook_add(UC_HOOK_MEM_WRITE, reset_store, begin=reset, end=reset)
cpu.emu_start(entry, 0x11000, timeout=2_000_000, count=250000)
if observed != [0x55aa]:
    raise AssertionError('missing reset after trap')
print('PASS simulated RV32 trap: unaligned 65536-byte arena wiped before reset, guards intact, invalid SP')
