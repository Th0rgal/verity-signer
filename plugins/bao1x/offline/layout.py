"""Boot the linked adapter with RAM-only records up to the first HAL call."""

from pathlib import Path
from struct import pack, unpack_from
import sys

from unicorn import Uc, UC_ARCH_RISCV, UC_MODE_RISCV32, UC_PROT_EXEC, UC_PROT_READ, UC_HOOK_CODE
from unicorn.riscv_const import UC_RISCV_REG_MTVEC, UC_RISCV_REG_PC, UC_RISCV_REG_SP, UC_RISCV_REG_A0, UC_RISCV_REG_RA

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'scripts'))
from gen_scheme_kat import collect

IMAGE = 0x60060300
LIMIT = 0x600A0000 - 768
RAM = 0x61000000
END = 0x61200000
elf = Path('layout.elf').read_bytes()
symbols = {name: int(address, 16) for address, kind, name in
           map(str.split, Path('layout.nm').read_text().splitlines()) if kind in ('T', 'A', 'B', 'R', 'D')}
entry, table = unpack_from('<II', elf, 24)
stride, count = unpack_from('<HH', elf, 42)
if entry != IMAGE or symbols['_start'] != entry or symbols['_trap_reset'] % 64:
    raise AssertionError('bad boot entry or trap alignment')
stack = symbols['_stack_top']
begin, end = symbols['_sbss'], symbols['_ebss']
if not (RAM <= symbols['_sdata'] <= symbols['_edata'] <= begin <= symbols['arena']
        <= end - 65536 and end + 4096 <= stack <= END and stack % 16 == 0):
    raise AssertionError('invalid SRAM layout')
cpu = Uc(UC_ARCH_RISCV, UC_MODE_RISCV32)
cpu.mem_map(IMAGE & ~4095, 0x40000, UC_PROT_READ | UC_PROT_EXEC)
cpu.mem_map(RAM, END - RAM)
cpu.mem_write(RAM, b'\xa5' * (END - RAM))
for index in range(count):
    kind, offset, virtual, physical, size, memory, flags, _ = unpack_from('<8I', elf, table + index * stride)
    if kind != 1:
        continue
    if size > memory or offset + size > len(elf):
        raise AssertionError('truncated load segment')
    if flags & 2:
        if flags & 1 or not RAM <= virtual <= virtual + memory <= end:
            raise AssertionError('unexpected writable mapping')
    elif virtual != physical or not IMAGE <= virtual <= virtual + memory <= LIMIT:
        raise AssertionError('mapping overlaps boot metadata or partition boundary')
    if size:
        if not IMAGE <= physical <= physical + size <= LIMIT:
            raise AssertionError('load bytes outside application payload')
        cpu.mem_write(physical, elf[offset:offset + size])
target = symbols['leankey_hw_entry']
cpu.emu_start(entry, target, timeout=2_000_000, count=200000)
if cpu.reg_read(UC_RISCV_REG_PC) != target or cpu.reg_read(UC_RISCV_REG_SP) != stack:
    raise AssertionError('startup failed to reach adapter with aligned stack')
if cpu.reg_read(UC_RISCV_REG_MTVEC) != symbols['_trap_reset']:
    raise AssertionError('wrong active trap vector')
if cpu.mem_read(begin, end - begin + 4) != bytes(end - begin) + b'\xa5' * 4:
    raise AssertionError('BSS not cleared exactly')
length = symbols['_edata'] - symbols['_sdata']
if length and cpu.mem_read(symbols['_sdata'], length) != cpu.mem_read(symbols['_sidata'], length):
    raise AssertionError('initial data not copied')
print(f'PASS linked RV32 startup: RAM fixture, BSS {end - begin}, data {length}, stack {stack:#x}')

vectors = collect((ROOT / 'refs/lean-sphincs/formal/Tests/Spec.lean').read_text())
public = bytes.fromhex(''.join(vectors['publicKey']['hex']))
initial = cpu.context_save()
memory = bytes(cpu.mem_read(RAM, END - RAM))


def record(slot, ticket):
    return pack('<II', 0x4c4b1a00 + slot, 340000) + public[:16] + pack('<II', ticket, ticket ^ 0xffffffff)


def intercept(machine, address, size, name):
    calls[name] += 1
    result = 0
    if name == 'usb_cdc_getc':
        result = 159 + calls[name] if calls[name] <= 36 else 0xffffffff
    elif name == 'usb_cdc_is_configured':
        result = int(calls[name] <= 2100)
    elif name == 'dabao_button_pressed':
        result = int(calls[name] > 1024)
    elif name in ('journal_read', 'journal_commit'):
        return
    elif name == 'usb_cdc_write':
        raise AssertionError('unexpected transmission')
    elif name in ('l_LeanKey_Fast_completeDemo', '_trap_reset'):
        machine.emu_stop()
        return
    machine.reg_write(UC_RISCV_REG_A0, result)
    machine.reg_write(UC_RISCV_REG_PC, machine.reg_read(UC_RISCV_REG_RA))


hooks = ('usb_cdc_init', 'usb_cdc_poll', 'usb_cdc_getc', 'usb_cdc_is_configured', 'dabao_button_pressed',
         'journal_read', 'journal_commit', 'usb_cdc_write', 'l_LeanKey_Fast_completeDemo', '_trap_reset')
for name in hooks:
    cpu.hook_add(UC_HOOK_CODE, intercept, name, begin=symbols[name], end=symbols[name])
before = record(0, 339998) + record(1, 339999)
after = record(0, 340000) + record(1, 339999)
for blocks, admitted in ((bytes(64), False), (after, False), (before, True)):
    calls = dict.fromkeys(hooks, 0)
    cpu.context_restore(initial)
    cpu.mem_write(RAM, memory)
    cpu.mem_write(symbols['blocks'], blocks)
    cpu.emu_start(target, 0, timeout=5_000_000, count=1000000)
    if calls['dabao_button_pressed'] != 2048 or calls['journal_read'] != 1 + admitted:
        raise AssertionError(f'wrong confirmation or read count: {calls}')
    if calls['journal_commit'] != admitted or calls['l_LeanKey_Fast_completeDemo'] != admitted:
        raise AssertionError(f'wrong charge or admission: {calls}')
    if cpu.mem_read(symbols['blocks'], 64) != (after if admitted else blocks):
        raise AssertionError('unexpected journal contents')
    if not admitted and (not calls['_trap_reset'] or any(cpu.mem_read(symbols['arena'], 65536))):
        raise AssertionError('rejection did not wipe before reset')
print('PASS linked RV32 adapter: blank and exhausted refused, last ticket committed before signer entry')
