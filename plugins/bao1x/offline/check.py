from pathlib import Path
from random import Random
import sys
from time import monotonic
from hashlib import sha256

from unicorn import (Uc, UcError, UC_ARCH_RISCV, UC_MODE_RISCV32, UC_ERR_EXCEPTION,
                     UC_PROT_READ, UC_PROT_WRITE, UC_PROT_EXEC)
from unicorn.riscv_const import (UC_RISCV_REG_A0, UC_RISCV_REG_PC, UC_RISCV_REG_RA,
                                 UC_RISCV_REG_SP)

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'refs/lean-sphincs/evm'))
import sphincs as oracle

ENTRY = 'l_LeanKey_Fast_chainF___redArg'
CODE = 0x10000
RETURN = 0x2dffc
STACK = 0x30000
SIZE = 65536
SYMBOLS = {name: int(address, 16) for address, kind, name in
           map(str.split, Path('chain.nm').read_text().splitlines()) if kind in ('T', 'A')}
ARENA = SYMBOLS['arena']
IMAGE = Path('chain.bin').read_bytes()


def machine():
    cpu = Uc(UC_ARCH_RISCV, UC_MODE_RISCV32)
    if len(IMAGE) > RETURN - CODE:
        raise ValueError('image overlaps return sentinel')
    cpu.mem_map(CODE, RETURN + 4 - CODE, UC_PROT_READ | UC_PROT_EXEC)
    cpu.mem_write(CODE, IMAGE)
    cpu.mem_map(STACK - 4096, 4096, UC_PROT_READ | UC_PROT_WRITE)
    cpu.mem_map(ARENA, SIZE, UC_PROT_READ | UC_PROT_WRITE)
    return cpu


def call(cpu, symbol, *args, timeout=10_000_000):
    cpu.reg_write(UC_RISCV_REG_SP, STACK)
    cpu.reg_write(UC_RISCV_REG_RA, RETURN)
    for index, value in enumerate(args):
        cpu.reg_write(UC_RISCV_REG_A0 + index, value)
    pc = SYMBOLS[symbol]
    started = monotonic()
    remaining = timeout
    while remaining > 0:
        cpu.emu_start(pc, RETURN, timeout=min(remaining, 30_000_000))
        pc = cpu.reg_read(UC_RISCV_REG_PC)
        if pc == RETURN:
            break
        elapsed = monotonic() - started
        remaining = timeout - int(elapsed * 1_000_000)
        print(f'{symbol}: {elapsed:.1f}s pc={pc:#x}')
    if cpu.reg_read(UC_RISCV_REG_PC) != RETURN or cpu.reg_read(UC_RISCV_REG_SP) != STACK:
        raise RuntimeError(f'{symbol}: timeout or invalid return')
    return cpu.reg_read(UC_RISCV_REG_A0)


def check_traps():
    for name, args in [('byte_array_uget', (ARENA, SIZE, 0)),
                       ('byte_array_uset', (ARENA, 0, 1, 42)),
                       ('byte_array_uset', (ARENA + 1, 0, 0, 42)),
                       ('box', (1, 0))]:
        try:
            call(machine(), 'lean_native_rt_' + name, *args)
        except UcError as error:
            if error.errno == UC_ERR_EXCEPTION:
                continue
            raise
        raise AssertionError(f'{name} accepted {args}')


def check_fill():
    cpu = machine()
    for offset, length in [(0, 200), (SIZE - 16, 16), (SIZE, 0)]:
        cpu.mem_write(ARENA, bytes(SIZE))
        if call(cpu, '__wrap_memset', ARENA + offset, 0xa5, length) != ARENA + offset:
            raise AssertionError('fill returned wrong pointer')
        if cpu.mem_read(ARENA, SIZE) != bytes(offset) + b'\xa5' * length + bytes(SIZE - offset - length):
            raise AssertionError('fill affected wrong bytes')
    for offset, length in [(-1, 1), (SIZE - 1, 2), (1, 0xffffffff)]:
        try:
            call(machine(), '__wrap_memset', ARENA + offset, 0, length)
        except UcError as error:
            if error.errno == UC_ERR_EXCEPTION:
                continue
            raise
        raise AssertionError('out-of-bounds fill accepted')
    print('PASS arena fill: exact regions and bounds traps')


def check_chain(offset, start, stop):
    rng = Random(offset + start)
    key, value = rng.randbytes(18), rng.randbytes(18)
    layer, tree, leaf, digit = rng.randrange(3), rng.getrandbits(64), 31, 35
    address = oracle.adrs(layer, tree, oracle.CHAIN, leaf, digit, 0xdeadbeef)
    expected = bytearray(rng.randbytes(SIZE))
    expected[offset:offset + 58] = key + address + value
    cpu = machine()
    cpu.mem_write(ARENA, bytes(expected))
    result = call(cpu, ENTRY, offset, 58, ARENA, start, stop)
    if result != ARENA:
        raise AssertionError(f'wrong returned buffer: {result:#x}')
    if start < stop:
        expected[offset + 36:offset + 40] = oracle.be32(stop - 1)
    expected[offset + 40:offset + 58] = oracle.chain(key, layer, tree, leaf, digit, value, start, stop)
    actual = cpu.mem_read(ARENA, SIZE)
    for index in range(400 if start < stop else 0, SIZE):
        if actual[index] != expected[index]:
            raise AssertionError(f'{offset=} {start=} {stop=} byte {index}: '
                                 f'{actual[index]:02x} != {expected[index]:02x}')
    print(f'PASS offset={offset} [{start}, {stop}): {actual[offset + 40:offset + 58].hex()}')


def check_demo():
    cpu = machine()
    message = bytes(range(160, 196))
    cpu.mem_write(ARENA + 500, message)
    symbol = 'l_LeanKey_Fast_demoTicket'
    for length in (0, 35, 36, 37, 0xffffffff):
        for pressed in (0, 1, 2):
            for charged in (0, 339999, 340000, 340001, 0xffffffff):
                expected = charged + 1 if length == 36 and pressed == 1 and charged < 340000 else 0
                if call(cpu, symbol, ARENA, length, pressed, charged) != expected:
                    raise AssertionError(f'wrong ticket: {length=} {pressed=} {charged=}')
    for index, original in enumerate(message):
        for value in range(256):
            if value != original:
                cpu.mem_write(ARENA + 500 + index, bytes([value]))
                if call(cpu, symbol, ARENA, 36, 1, 0):
                    raise AssertionError(f'accepted substitution: {index=} {value=}')
        cpu.mem_write(ARENA + 500 + index, bytes([original]))
    print('PASS RV32 demo: 75 input combinations and 9180 single-byte substitutions')
    rejected = bytearray(SIZE)
    rejected[646] = 1
    for length, pressed, charged, persisted in [(36, 1, 0, 0), (36, 1, 10, 10), (36, 1, 10, 12),
                                                (36, 1, 340000, 340001), (36, 0, 0, 1), (35, 1, 0, 1)]:
        cpu.mem_write(ARENA, b'\x5a' * SIZE)
        cpu.mem_write(ARENA + 500, message)
        result = call(cpu, 'l_LeanKey_Fast_finishDemo', ARENA, length, pressed, charged, persisted)
        if result != ARENA or cpu.mem_read(ARENA, SIZE) != rejected:
            raise AssertionError('refused request left data')
        if call(cpu, 'l_LeanKey_Fast_replySize', ARENA):
            raise AssertionError('refused request released data')
    print('PASS RV32 refusal: missing, stale or incorrect commit, exhausted, unconfirmed, short')


def check_journal():
    cpu = machine()
    cpu.mem_write(ARENA + 500, bytes(range(160, 196)))
    for left, right in [(0, 0), (1, 0), (1, 2), (339998, 339999), (340000, 339999), (0xffffffff, 0)]:
        high = max(left, right)
        ticket = high + 1 if high < 340000 else 0
        slot = int(left > right)
        if call(cpu, 'l_LeanKey_Fast_prepareDemo', ARENA, 36, 1, left, right) != ticket:
            raise AssertionError('bad proposed ticket')
        if call(cpu, 'l_LeanKey_Fast_Journal_target', left, right) != slot:
            raise AssertionError('wrong journal slot')
        expected = [left, right]
        expected[slot] = ticket
        for read in ([left, right], expected, expected[::-1], [ticket, ticket]):
            actual = call(cpu, 'l_LeanKey_Fast_Journal_acknowledge', 340000, left, right, *read)
            if actual != (ticket if read == expected else 0):
                raise AssertionError('bad journal readback')
    for left, right in [(1, 1), (0, 42), (42, 0), (0xffffffff, 0), (340000, 340001)]:
        cpu.mem_write(ARENA + 500, bytes(range(160, 196)))
        if call(cpu, 'l_LeanKey_Fast_prepareDemo', ARENA, 36, 1, left, right):
            raise AssertionError('torn journal yielded a ticket')
        after = [left, right]
        after[int(left > right)] = (max(after) + 1) & 0xffffffff
        result = call(cpu, 'l_LeanKey_Fast_completeDemo', ARENA, 36, 1, left, right, *after)
        if result != ARENA or call(cpu, 'l_LeanKey_Fast_replySize', ARENA) != 0:
            raise AssertionError('torn journal authorized a reply')
    print('PASS RV32 torn journal: five invalid pairs refused at preparation and release')
    for read in [(1, 2), (1, 3), (3, 3), (0, 0)]:
        cpu.mem_write(ARENA + 500, bytes(range(160, 196)))
        result = call(cpu, 'l_LeanKey_Fast_completeDemo', ARENA, 36, 1, 1, 2, *read)
        if result != ARENA or call(cpu, 'l_LeanKey_Fast_replySize', ARENA) != 0:
            raise AssertionError('invalid journal authorized a reply')
    print('PASS RV32 journal: recovery, slot choice, exact readback, cutoff and refusal')


def check_seal():
    for flag in (0, 1, 255):
        cpu = machine()
        source = bytearray(Random(flag).randbytes(SIZE))
        source[646] = flag
        cpu.mem_write(ARENA, bytes(source))
        length = call(cpu, 'l_LeanKey_Fast_replySize', ARENA)
        if length != (0 if flag else 5646):
            raise AssertionError('wrong release length')
        expected = bytearray(SIZE)
        expected[23000:23000 + length] = source[23000:23000 + length]
        if call(cpu, 'l_LeanKey_Fast_sealReply', ARENA) != ARENA or cpu.mem_read(ARENA, SIZE) != expected:
            raise AssertionError(f'cleanup mismatch for {flag=}')
    print('PASS RV32 cleanup: success, failure and noncanonical failure')


def check_signer():
    root = Path(__file__).resolve().parents[3]
    sys.path.insert(0, str(root / 'scripts'))
    import gen_scheme_kat
    blocks = gen_scheme_kat.collect((root / 'refs/lean-sphincs/formal/Tests/Spec.lean').read_text())
    expected = {name: bytes.fromhex(''.join(blocks[name]['hex']))
                for name in ('publicKey', 'signature')}
    cpu = machine()
    cpu.mem_write(ARENA + 400, bytes(range(0x80, 0xa0)))
    cpu.mem_write(ARENA + 500, bytes(range(0xa0, 0xc4)))
    for operation in ('keygenF', 'signF'):
        cpu.mem_write(STACK - 4096, b'\xa5' * 4096)
        started = monotonic()
        result = call(cpu, 'l_LeanKey_Fast_' + operation, ARENA, timeout=1800_000_000)
        data = bytes(cpu.mem_read(ARENA, SIZE))
        if result != ARENA or data[646]:
            raise AssertionError(f'{operation}: invalid pointer or failure flag')
        public = data[432:450] + data[482:500]
        if public != expected['publicKey']:
            raise AssertionError(f'{operation}: public key {public.hex()}')
        touched = len(bytes(cpu.mem_read(STACK - 4096, 4096)).lstrip(b'\xa5'))
        print(f'PASS RV32 {operation} {monotonic() - started:.3f}s stack watermark {touched} bytes')
    signature = data[23000:28646]
    if signature != expected['signature'] or not oracle.verify(public, bytes(range(0xa0, 0xc4)), signature):
        raise AssertionError('signature mismatch or verification failure')
    print('PASS RV32 signature', sha256(signature).hexdigest())


if __name__ == '__main__':
    print('RV32 flat SHA256', sha256(IMAGE).hexdigest())
    check_traps()
    print('PASS four shim rejection cases')
    check_fill()
    check_seal()
    check_demo()
    check_journal()
    for case in [(400, 0, 0), (401, 15, 3), (400, 0, 1), (513, 7, 12),
                 (SIZE - 58, 0, 15), (999, 0x010203ff, 0x01020401),
                 (400, 0xfffffffe, 0xffffffff)]:
        check_chain(*case)
    if '--signer' in sys.argv:
        check_signer()
