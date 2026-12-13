"""Exercise the RV32 CDC writer with simulated controller events, without a device."""

from pathlib import Path
from struct import pack, unpack

from unicorn import Uc, UC_ARCH_RISCV, UC_MODE_RISCV32, UC_HOOK_MEM_READ, UC_HOOK_MEM_WRITE
from unicorn.riscv_const import UC_RISCV_REG_A0, UC_RISCV_REG_RA, UC_RISCV_REG_SP, UC_RISCV_REG_PC

STATUS = 0x50202424
DOOR = 0x50202440
DMA = 0x5003B000
EVENTS = DMA + 0x100
TRANSFERS = DMA + 0x1600
EP0 = DMA + 0x500
SOURCE = 0x40000
RETURN = 0x2F000
SYMBOLS = {name: int(address, 16) for address, kind, name in
           map(str.split, Path('fixture.nm').read_text().splitlines()) if kind == 'T'}
IMAGE = Path('fixture.bin').read_bytes()


def call(cpu, symbol, *args):
    cpu.reg_write(UC_RISCV_REG_SP, 0x30000)
    cpu.reg_write(UC_RISCV_REG_RA, RETURN)
    for index, value in enumerate(args):
        cpu.reg_write(UC_RISCV_REG_A0 + index, value)
    cpu.emu_start(SYMBOLS[symbol], RETURN, timeout=5_000_000)
    if cpu.reg_read(UC_RISCV_REG_PC) != RETURN or cpu.reg_read(UC_RISCV_REG_SP) != 0x30000:
        raise AssertionError('writer failed to return within deadline')
    return cpu.reg_read(UC_RISCV_REG_A0)


def configured():
    cpu = Uc(UC_ARCH_RISCV, UC_MODE_RISCV32)
    cpu.mem_map(0x10000, 0x20000)
    cpu.mem_map(SOURCE, 0x10000)
    cpu.mem_map(DMA, 0x5000)
    cpu.mem_map(0x50202000, 0x1000)
    cpu.mem_write(0x10000, IMAGE)
    call(cpu, 'fixture_init')
    return cpu


def control_transfers():
    for mode in ('wrap', 'overlap', 'data-only', 'reordered', 'duplicate', 'error', 'residual',
                 'high-address', 'unexpected', 'reconfigure', 'initial-late', 'initial-error',
                 'initial-missing', 'host-tag-error'):
        cpu = configured()
        count = 0

        def event(low, high=0, result=1 << 24, kind=32):
            nonlocal count
            flags = (kind << 10) | (1 ^ ((count // 32) % 2))
            cpu.mem_write(EVENTS + (count % 32) * 16, pack('<4I', low, high, result, flags))
            count += 1
            cpu.mem_write(STATUS, pack('<I', 8))
            call(cpu, 'usb_cdc_poll')

        if mode.startswith('initial-'):
            call(cpu, 'fixture_bootstrap')
            event(0x01000680, 64 << 16, 0, 40)
            if mode != 'initial-missing':
                event(EP0, result=(4 if mode == 'initial-error' else 193) << 24)
            event(EP0 + 16)
            event(EP0 + 32)
            if mode == 'initial-missing':
                for index in range(7):
                    event(0x01000680, 64 << 16, 0, 40)
                    event(EP0 + ((3 + 2 * index) % 15) * 16)
                    event(EP0 + ((4 + 2 * index) % 15) * 16)
        elif mode == 'host-tag-error':
            event(0x01000680, 64 << 16, 0, 40)
            event(EP0, result=193 << 24)
        elif mode == 'reconfigure':
            event(0x10900, 0, 0, 40)
        elif mode == 'unexpected':
            event(EP0)
        else:
            for attempt in range(32 if mode == 'wrap' else 1):
                event(0x21a1 if attempt % 2 == 0 else 0x2021, 7 << 16, 0, 40)
                data = EP0 + (attempt * 2 % 15) * 16
                status = EP0 + ((attempt * 2 + 1) % 15) * 16
                if not unpack('<I', cpu.mem_read(data + 12, 4))[0] & 32:
                    raise AssertionError('missing completion request')
                if mode in ('overlap', 'data-only'):
                    if mode == 'data-only':
                        event(data)
                    before = cpu.mem_read(DMA, 0x5000)[0x500:]
                    event(0x880, 1 << 16, 0, 40)
                    if before != cpu.mem_read(DMA, 0x5000)[0x500:]:
                        raise AssertionError('overlapping setup changed owned DMA')
                elif mode == 'wrap':
                    event(data)
                    event(status)
                elif mode == 'duplicate':
                    event(data)
                    event(data)
                else:
                    event(status if mode == 'reordered' else data, int(mode == 'high-address'),
                          ((4 if mode == 'error' else 1) << 24) | int(mode == 'residual'))
        if call(cpu, 'usb_cdc_is_configured') != int(mode in ('wrap', 'initial-late', 'initial-missing')):
            raise AssertionError(f'wrong EP0 session state: {mode}')
        print(f'PASS EP0 {mode}')


def receive():
    for mode in ('fragmented', 'overflow', 'error', 'wrong-trb', 'residual'):
        cpu = configured()
        sizes = {'fragmented': [1, 0, 17, 18], 'overflow': [512] * 4}.get(mode, [36])
        count = 0
        for index, length in enumerate(sizes):
            chunk = bytes((count + pos) % 256 for pos in range(length))
            count += length
            cpu.mem_write(DMA + 0x2b00, chunk)
            pointer = TRANSFERS + 1024 + index * 16 + (16 if mode == 'wrong-trb' else 0)
            code = 4 if mode == 'error' else 1 if length == 512 else 13
            residual = 513 if mode == 'residual' else 512 - length
            cpu.mem_write(EVENTS + index * 16,
                          pack('<4I', pointer, 0, (code << 24) | residual, (7 << 16) | (32 << 10) | 1))
            cpu.mem_write(STATUS, pack('<I', 8))
            call(cpu, 'usb_cdc_poll')
        if call(cpu, 'usb_cdc_is_configured') != int(mode == 'fragmented'):
            raise AssertionError('unexpected RX session state')
        if mode == 'fragmented':
            if bytes(call(cpu, 'usb_cdc_getc') for _ in range(36)) != bytes(range(36)):
                raise AssertionError('fragment assembly mismatch')
        if call(cpu, 'usb_cdc_getc') != 0xffffffff:
            raise AssertionError('unread bytes left in RX queue')
        print(f'PASS RX {mode}')


def check(length, budget, outcome='ok'):
    cpu = configured()
    source = bytes((index * 19 + index // 512) % 256 for index in range(length))
    cpu.mem_write(SOURCE, source)
    submitted = bytearray()
    pending = None
    polls = 0
    events = 0

    def door(machine, access, address, size, value, data):
        nonlocal pending
        if value in (0, 7) and outcome in ('late', 'between', 'pending', 'dtr'):
            return
        if pending or value != 6:
            raise AssertionError('overlapping or unexpected transfer')
        descriptor = TRANSFERS + (events % 63) * 16
        pointer, high, size_word, flags = unpack('<4I', machine.mem_read(descriptor, 16))
        count = size_word & 0x3FFFF
        if high or count != min(512, length - len(submitted)) or not count:
            raise AssertionError('incorrect transfer length')
        if pointer != DMA + 0x2D00 or (flags & 1) != (1 ^ ((events // 63) % 2)):
            raise AssertionError('incorrect DMA pointer or cycle')
        pending = (pointer, bytes(machine.mem_read(pointer, count)), polls)
        submitted.extend(pending[1])

    def status(machine, access, address, size, value, data):
        nonlocal pending, polls, events
        polls += 1
        machine.mem_write(STATUS, bytes(4))
        if outcome == 'dtr' and polls in (1, 2):
            setup = 0x2221 | ((2 - polls) << 16)
            if polls == 2:
                machine.mem_write(EVENTS + 16, pack('<4I', EP0, 0, 1 << 24, (32 << 10) | 1))
            machine.mem_write(EVENTS + (polls - 1) * 32, pack('<4I', setup, 0, 0, (40 << 10) | 1))
            machine.mem_write(STATUS, pack('<I', 8))
            return
        if polls == {'late': 1, 'pending': 2, 'between': 5}.get(outcome):
            machine.mem_write(EVENTS + events * 16,
                              pack('<4I', TRANSFERS + 1024, 0, (13 << 24) | 511, (7 << 16) | (32 << 10) | 1))
            machine.mem_write(STATUS, pack('<I', 8))
            return
        if not pending:
            return
        pointer, chunk, start = pending
        if machine.mem_read(pointer, len(chunk)) != chunk:
            raise AssertionError('DMA data changed before completion')
        if polls - start < 3 or outcome == 'stall':
            return
        event_type = 34 if outcome in ('disconnect', 'reset') else 32
        if outcome == 'reset':
            machine.mem_write(0x50202430, pack('<I', 1 | (1 << 21)))
        code = 13 if outcome == 'short' else 4 if outcome == 'error' else 1
        flags = (6 << 16) | (event_type << 10) | (1 ^ ((events // 32) % 2))
        residual = int(outcome == 'residual')
        pointer = TRANSFERS + (events % 63) * 16 + (16 if outcome == 'wrong-trb' else 0)
        machine.mem_write(EVENTS + (events % 32) * 16,
                          pack('<4I', pointer, 0, (code << 24) | residual, flags))
        machine.mem_write(STATUS, pack('<I', 8))
        events += 1
        pending = None

    cpu.hook_add(UC_HOOK_MEM_READ, status, begin=STATUS, end=STATUS)
    cpu.hook_add(UC_HOOK_MEM_WRITE, door, begin=DOOR, end=DOOR)
    result = call(cpu, 'usb_cdc_write_bounded', SOURCE, length, budget)
    if polls > budget or submitted != source[:len(submitted)]:
        raise AssertionError('poll budget or prefix violated')
    if outcome == 'ok':
        if result != 1 or pending or submitted != source:
            raise AssertionError('incomplete successful transfer')
    else:
        if result or call(cpu, 'usb_cdc_write_bounded', SOURCE, length, 500):
            raise AssertionError('failed transfer not latched')
        if outcome != 'budget' and len(submitted) > 512:
            raise AssertionError('continued after failure')
        if outcome in ('late', 'pending', 'between', 'dtr') and len(submitted) != (0 if outcome == 'late' else 512):
            raise AssertionError('wrong cancellation boundary')
    print(f'PASS {outcome} {length=} {polls=} submitted={len(submitted)}')


def command_timeouts():
    control = 0x50202478
    enable = 0x50202460
    for mode in ('busy', 'timeout', 'disabled', 'enabled'):
        cpu = configured()
        if mode == 'busy':
            cpu.mem_write(control, pack('<I', 0xABCD0001))
        if mode in ('disabled', 'enabled'):
            def ready(machine, access, address, size, value, data):
                machine.mem_write(control, bytes(4))
            cpu.hook_add(UC_HOOK_MEM_READ, ready, begin=control, end=control)
        if mode == 'enabled':
            cpu.mem_write(enable, pack('<I', 1 << 6))
        expected = int(mode == 'enabled')
        if call(cpu, 'fixture_enable') != expected or call(cpu, 'usb_cdc_is_configured') != expected:
            raise AssertionError(f'wrong command status: {mode}')
        if mode == 'busy' and cpu.mem_read(control, 4) != pack('<I', 0xABCD0001):
            raise AssertionError('busy command overwritten')
        if not expected and call(cpu, 'usb_cdc_write_bounded', SOURCE, 0, 5):
            raise AssertionError('controller failure did not latch')
        print(f'PASS command {mode}')


def button_release():
    cpu = configured()
    base = 0x5012f000
    output = base + 78 * 4
    enable = base + 84 * 4
    pull = base + 90 * 4
    mask = 1 << 13
    cpu.mem_map(base, 4096)
    states = []

    def observe(machine, access, address, size, value, data):
        if address == output and value & mask:
            raise AssertionError('driving PC13 high against a possible closed switch')
        if address == enable:
            states.append(bool(value & mask))

    cpu.hook_add(UC_HOOK_MEM_WRITE, observe, begin=base, end=base + 4095)
    call(cpu, 'fixture_release')
    if states != [True, False] or not unpack('<I', cpu.mem_read(pull, 4))[0] & mask:
        raise AssertionError('PC13 not released to pulled-up input')
    print('PASS PC13 release: low drive to pulled-up input, no high drive')


button_release()
control_transfers()
command_timeouts()
receive()
for size in (0, 1, 511, 512, 513, 2048, 5646, 32769):
    check(size, 300)
for failure in ('stall', 'disconnect', 'reset', 'short', 'error', 'residual', 'wrong-trb',
                'late', 'pending', 'between', 'dtr'):
    check(5646, 60, failure)
for allowance in (0, 1, 2, 17, 47):
    check(5646, allowance, 'budget')
check(5646, 48)
