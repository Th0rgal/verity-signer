"""Run the installed public payload with synthetic USB, PC13, SCE and durable media."""

import ctypes
from hashlib import sha256
from pathlib import Path
import struct
import subprocess
import sys

from unicorn import Uc, UC_ARCH_RISCV, UC_MODE_RISCV32, UC_HOOK_CODE, UC_QUERY_TIMEOUT
from unicorn.riscv_const import UC_RISCV_REG_A0, UC_RISCV_REG_A1, UC_RISCV_REG_PC, UC_RISCV_REG_RA

BUILD = Path(__file__).resolve().parents[1] / 'build'
LIVE = BUILD / 'live'
if not __debug__ or sys.byteorder != 'little':
    raise SystemExit('requires little-endian host and Python assertions')
REFERENCE = BUILD.parents[2] / 'refs/lean-sphincs/evm'
assert sha256((REFERENCE / 'sphincs.py').read_bytes()).hexdigest() == 'fb4c8d2cb0f3e3ec741e907b50fa66de564bebc3104889948d21453da8ed89e4'
sys.path.insert(0, str(REFERENCE))
import sphincs

PAYLOAD = (LIVE / 'live.bin').read_bytes()
ELF = LIVE / 'live.elf'
assert sha256(PAYLOAD).hexdigest() == '80f05427fadfee1bfefeb77aa757ef2a9a5d7c20bae63c81ba6fdfb9711a0d8b'
assert sha256(ELF.read_bytes()).hexdigest() == '315d1eb8d290ff868320c51d02df4ee83542cde4c65d4251c741f02dcd1f312f'
SYMBOLS = {name: int(address, 16) for address, _, name in
           (line.split() for line in subprocess.check_output(['llvm-nm-18', ELF], text=True).splitlines())}
PUBLIC = (BUILD / 'provision/public.bin').read_bytes()
assert sha256(PUBLIC).hexdigest() == '5faa1699a1c56c5994a559b90a13d4761b8a803dbe4f066c1f983e414efa8881'
RETAINED = PUBLIC[:37122].ljust(37152, b'\0')
MESSAGE = bytes(range(160, 196))
KEY = PUBLIC[32:50] + PUBLIC[82:100]
assert len(PUBLIC) == 37122 + 5646 and sphincs.verify(KEY, MESSAGE, PUBLIC[37122:])
PERMUTE = ctypes.CDLL('libnettle.so.8').nettle_sha3_permute
PERMUTE.argtypes = [ctypes.POINTER(ctypes.c_uint64)]
PERMUTE.restype = None


def swap(data):
    words = struct.unpack('<50I', data)
    return struct.pack('<50I', *(words[index ^ 1] for index in range(50)))


class Media:
    def __init__(self):
        self.counter = 0
        self.pages = [struct.pack('<8I', 0x4c4b1a00 + slot, 340000, 0xe32e9144, 0xb13743d2,
                                  0x724a6a5f, 0x0a66a7f5, 0, 0xffffffff) for slot in range(2)]


def visit(media, mode):
    cpu = Uc(UC_ARCH_RISCV, UC_MODE_RISCV32)
    cpu.mem_map(0x61000000, 0x200000)
    cpu.mem_map(0x60060000, 0x35000)
    cpu.mem_map(0x40000000, 0x50000)
    cpu.mem_write(0x60060090, struct.pack('<I', len(PAYLOAD) + 636))
    cpu.mem_write(0x60060300, PAYLOAD)
    cpu.mem_write(0x40040064, struct.pack('<I', 2))
    cpu.mem_write(0x40028004, struct.pack('<I', 8))
    cpu.mem_write(0x61011000, b'\xa5' * (0x61200000 - 0x61011000))
    incoming = bytearray(b'D' + (bytes(36) if mode == 'wrong' else MESSAGE))
    outputs = []
    phase = calls = flags = samples = 0
    isolated = False
    staged = bytearray(32)
    command = None

    def read_media(machine, offset, size, user):
        assert size == 4 and offset % 4 == 0
        if offset >= 2048:
            return struct.unpack_from('<I', RETAINED, offset - 2048)[0]
        return struct.unpack_from('<I', media.pages[offset // 1024], offset % 1024)[0]

    def write_media(machine, offset, size, value, user):
        nonlocal command
        slot, pos = divmod(offset, 1024)
        assert isolated and slot < 2 and pos < 32 and size == 4
        control, = struct.unpack('<I', cpu.mem_read(0x40000000, 4))
        if control == 0xfc00:
            struct.pack_into('<I', staged, pos, value)
        elif control == 0xfc02 and value == 0x5200 and pos == 0:
            command = slot
        else:
            assert control == 0xfc02 and value == 0x9528 and pos == 0 and command == slot
            assert struct.unpack_from('<I', staged, 24)[0] == media.counter
            if mode != 'cut':
                media.pages[slot] = bytes(staged)
            command = None

    def read_counter(machine, offset, size, user):
        assert size == 4 and offset % 32 == 0 and offset <= 33 * 32
        return media.counter if offset == 0 else 0

    def increment(machine, offset, size, value, user):
        assert isolated and offset == 0 and value == 0 and size == 4
        media.counter += 1

    def hash_read(machine, offset, size, user):
        return flags if offset == 12 else registers.get(offset, 0)

    def hash_write(machine, offset, size, value, user):
        nonlocal flags, calls
        if offset == 12:
            flags &= ~value
        elif offset == 4:
            assert value == 0x5a and registers[0] == 6 and not flags
            state = (ctypes.c_uint64 * 25).from_buffer_copy(swap(cpu.mem_read(0x40020400, 200)))
            PERMUTE(state)
            cpu.mem_write(0x40020600, swap(bytes(state)))
            calls += 1
            flags = 1
        else:
            registers[offset] = value

    registers = {}
    cpu.mem_unmap(0x4002b000, 4096)
    cpu.mmio_map(0x4002b000, 4096, hash_read, None, hash_write, None)
    cpu.mmio_map(0x60095000, 0xa000, read_media, None, write_media, None)
    cpu.mmio_map(0x603db000, 4096, read_counter, None, increment, None)

    def peripheral(machine, address, size, name):
        nonlocal phase, isolated, samples
        result = 1
        if name == 'usb_cdc_init':
            phase += 1
            if phase == 2:
                assert isolated and not incoming
                incoming.extend(b'X' if mode == 'lost' else b'G')
        elif name == 'usb_cdc_getc':
            result = incoming.pop(0) if incoming else 0xffffffff
        elif name == 'usb_cdc_write':
            data = bytes(cpu.mem_read(cpu.reg_read(UC_RISCV_REG_A0), cpu.reg_read(UC_RISCV_REG_A1)))
            outputs.append(data)
            if phase == 1:
                assert data == b'Y'
                if mode == 'cancel':
                    incoming.extend(b'X')
            else:
                assert phase == 2 and data == PUBLIC[37122:] and sphincs.verify(KEY, MESSAGE, data)
                incoming.extend(b'X')
        elif name == 'dabao_button_pressed':
            samples += 1
            result = int(outputs == [b'Y'] and mode != 'cancel')
        elif name == 'dabao_hold_disconnect':
            assert samples >= 4096 + 65536 and not isolated
            isolated = True
        cpu.reg_write(UC_RISCV_REG_A0, result)
        cpu.reg_write(UC_RISCV_REG_PC, cpu.reg_read(UC_RISCV_REG_RA))

    for name in ('usb_cdc_init', 'usb_cdc_getc', 'usb_cdc_write', 'usb_cdc_poll',
                 'usb_cdc_is_configured', 'dabao_button_pressed', 'dabao_hold_disconnect'):
        cpu.hook_add(UC_HOOK_CODE, peripheral, name, SYMBOLS[name], SYMBOLS[name])
    for address in (0x60076794, 0x600767e2, 0x60076862, 0x6007694c, 0x60076a22, 0x60076b82,
                    0x60076bfe, 0x60076c4a, 0x60076c6c):
        assert cpu.mem_read(address, 4) == b'\x0f\x50\x00\x00'
        cpu.hook_add(UC_HOOK_CODE, lambda machine, pc, size, user: machine.reg_write(UC_RISCV_REG_PC, pc + 4),
                     None, address, address)
    try:
        cpu.emu_start(SYMBOLS['_start'], 0x600603ac, timeout=180000000)
    finally:
        pc = cpu.reg_read(UC_RISCV_REG_PC)
        print(mode, hex(pc), 'counter', media.counter, 'output lengths', list(map(len, outputs)), 'SCE', calls, flush=True)
    assert not cpu.query(UC_QUERY_TIMEOUT) and pc == 0x600603ac
    assert cpu.mem_read(0x40040080, 4) == struct.pack('<I', 0x55aa)
    assert not any(cpu.mem_read(SYMBOLS['arena'], 65536))
    assert cpu.reg_read(UC_RISCV_REG_RA) == 0x60060362
    assert outputs == {'wrong': [], 'locked': [], 'cancel': [b'Y'], 'cut': [b'Y'],
                       'lost': [b'Y'], 'sign': [b'Y', PUBLIC[37122:]]}[mode]
    if mode == 'sign':
        stack = bytes(cpu.mem_read(0x61011000, 0x61200000 - 0x61011000))
        print('observed changed stack span', len(stack.lstrip(b'\xa5')) - 16, flush=True)


if __name__ == '__main__':
    media = Media()
    for mode, expected in [('wrong', 0), ('cancel', 0), ('sign', 1), ('lost', 2), ('sign', 3), ('cut', 4), ('locked', 4)]:
        visit(media, mode)
        assert media.counter == expected
