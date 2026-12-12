"""Run the actual public chain image, substituting only the USB calls."""

from pathlib import Path
import sys

from unicorn import Uc, UC_ARCH_RISCV, UC_MODE_RISCV32, UC_HOOK_CODE, UC_PROT_READ, UC_PROT_EXEC
from unicorn.riscv_const import UC_RISCV_REG_A0, UC_RISCV_REG_A1, UC_RISCV_REG_PC, UC_RISCV_REG_RA

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'refs/lean-sphincs/evm'))
import sphincs

symbols = {name: int(address, 16) for address, kind, name in
           map(str.split, Path('probe.nm').read_text().splitlines()) if kind in ('T', 'B')}
raw = Path('probe.bin').read_bytes()
expected = sphincs.chain(bytes(18), 0, 0, 0, 0, bytes(18), 0, 15)
if symbols['_start'] != 0x60060300 or symbols['_trap_reset'] % 64 or not 0 < len(raw) <= 0x40000 - 1536:
    raise AssertionError('unsafe payload layout')


def intercept(machine, address, size, name):
    result = 0
    if name == 'usb_cdc_getc':
        result = command
    elif name == 'usb_cdc_is_configured':
        result = 1
    elif name == 'usb_cdc_write':
        pointer = machine.reg_read(UC_RISCV_REG_A0)
        if pointer != symbols['arena'] + 440 or machine.reg_read(UC_RISCV_REG_A1) != 18:
            raise AssertionError('wrong public response window')
        replies.append(bytes(machine.mem_read(pointer, 18)))
        result = 1
    machine.reg_write(UC_RISCV_REG_A0, result)
    machine.reg_write(UC_RISCV_REG_PC, machine.reg_read(UC_RISCV_REG_RA))


for command in (0x4b, 0x4a):
    replies = []
    cpu = Uc(UC_ARCH_RISCV, UC_MODE_RISCV32)
    cpu.mem_map(0x60060000, 0x40000, UC_PROT_READ | UC_PROT_EXEC)
    cpu.mem_write(symbols['_start'], raw)
    cpu.mem_map(0x61000000, 0x200000)
    cpu.mem_write(0x61000000, b'\xa5' * 0x200000)
    for name in ('usb_cdc_init', 'usb_cdc_poll', 'usb_cdc_is_configured', 'usb_cdc_getc', 'usb_cdc_write'):
        cpu.hook_add(UC_HOOK_CODE, intercept, name, begin=symbols[name], end=symbols[name])
    cpu.emu_start(symbols['_start'], symbols['_trap_reset'], timeout=5_000_000, count=10000000)
    if cpu.reg_read(UC_RISCV_REG_PC) != symbols['_trap_reset'] or replies != ([expected] if command == 0x4b else []):
        raise AssertionError('unexpected chain response or return path')
print('PASS public chain probe, simulated USB:', expected.hex())
