from hashlib import sha256
from pathlib import Path
import sys

from unicorn import (UcError, UC_ERR_EXCEPTION, UC_HOOK_CODE, UC_HOOK_MEM_WRITE_PROT,
                     UC_PROT_READ, UC_PROT_WRITE)

from check import ARENA, SIZE, STACK, SYMBOLS, call, check_fill, machine, oracle
from verify_full import fixture

PIN = '5faa1699a1c56c5994a559b90a13d4761b8a803dbe4f066c1f983e414efa8881'
SNAPSHOT = 0x60000
PAGE = b'\xa5' * 4096
LAST = (36, 1, 339998, 339999, 340000, 339999)


def restore(path):
    raw = path.read_bytes()
    if len(raw) != 42768 or sha256(raw).hexdigest() != PIN:
        raise ValueError('unexpected public.bin length or SHA256')
    retained, digest, signature = raw[:37090], raw[37090:37122], raw[37122:]
    if oracle.keccak256(retained) != digest:
        raise ValueError('retained digest mismatch')
    kat = fixture()
    public = bytes(kat[432:450] + kat[482:536])
    if retained[32:50] + retained[82:100] != public[:36] or signature != kat[23000:28646]:
        raise ValueError('upstream key or signature mismatch')
    source = bytearray(SIZE)
    source[400:500] = retained[:100]
    source[3900:4044] = retained[100:244]
    source[28648:65494] = retained[244:]
    source[500:536] = public[36:]
    source[65494:65526] = digest
    return bytes(source), public, signature


def setup(source):
    cpu = machine()
    cpu.mem_write(ARENA, source)
    cpu.mem_map(SNAPSHOT, len(PAGE), UC_PROT_READ | UC_PROT_WRITE)
    cpu.mem_write(SNAPSHOT, PAGE)
    return cpu


def check_memory(cpu, label, expected, snapshot):
    if cpu.mem_read(ARENA, SIZE) != expected:
        raise AssertionError(f'{label}: arena mismatch')
    if cpu.mem_read(SNAPSHOT, len(PAGE)) != snapshot:
        raise AssertionError(f'{label}: snapshot page mismatch')


def check_traps(source):
    for pointers in [(ARENA + 1, SNAPSHOT), (ARENA, SNAPSHOT + 1), (SNAPSHOT, ARENA),
                     (ARENA, ARENA), (SNAPSHOT, SNAPSHOT)]:
        cpu = setup(source)
        try:
            call(cpu, 'checked_entry', *pointers, *LAST)
        except UcError as error:
            if error.errno != UC_ERR_EXCEPTION:
                raise
        else:
            raise AssertionError(f'no trap for {pointers}')
        check_memory(cpu, pointers, source, PAGE)
    print('PASS checked_entry pointer traps: wrong, swapped and aliased, both buffers unchanged')


def check_copy(source):
    for dst, src, count in [(0, SIZE - 16, 16), (SIZE - 16, 400, 16), (SIZE, SIZE, 0)]:
        cpu = setup(source)
        expected = bytearray(source)
        expected[dst:dst + count] = source[src:src + count]
        if call(cpu, '__wrap_memcpy', ARENA + dst, ARENA + src, count) != ARENA + dst:
            raise AssertionError('copy returned wrong destination')
        check_memory(cpu, 'copy', expected, PAGE)
    for invalid, count in [(ARENA - 1, 1), (ARENA + SIZE - 1, 2), (SNAPSHOT, 1), (ARENA + 1, 0xffffffff)]:
        for dst, src in [(invalid, ARENA), (ARENA, invalid)]:
            cpu = setup(source)
            try:
                call(cpu, '__wrap_memcpy', dst, src, count)
            except UcError as error:
                if error.errno != UC_ERR_EXCEPTION:
                    raise
            else:
                raise AssertionError('out-of-range copy did not trap')
            check_memory(cpu, 'copy trap', source, PAGE)
    print('PASS arena copy: exact regions and bounds traps')


def check_refusals(source):
    refused = bytearray(SIZE)
    refused[646] = 1
    cases = {
        'short': (35, *LAST[1:]),
        'unconfirmed': (36, 0, *LAST[2:]),
        'noncanonical confirmation': (36, 2, *LAST[2:]),
        'torn journal': (36, 1, 339997, 339999, 340000, 339999),
        'exhausted': (36, 1, 340000, 339999, 340000, 340001),
        'stale': (*LAST[:4], 339998, 339999),
        'swapped readback': (*LAST[:4], 339999, 340000),
        'changed other slot': (*LAST[:4], 340000, 340000),
    }

    def reject(label, arena, args):
        cpu = setup(arena)
        if call(cpu, 'checked_entry', ARENA, SNAPSHOT, *args) != ARENA:
            raise AssertionError(f'{label}: wrong return pointer')
        check_memory(cpu, label, refused, PAGE)

    for label, args in cases.items():
        reject(label, source, args)
    for offset in range(500, 536):
        changed = bytearray(source)
        changed[offset] ^= 1
        reject(f'message byte {offset}', bytes(changed), LAST)
    print(f'PASS {len(cases)} admission refusals and 36 message mutations, wipe and untouched snapshot')


def run_checked(source, public, signature, corrupt):
    cpu = setup(source)
    cpu.mem_write(STACK - 4096, PAGE)
    cpu.mem_protect(ARENA, SIZE, UC_PROT_READ)
    transitions = []

    def freeze(machine_, access, address, size, value, data):
        check_memory(machine_, 'before first arena write', source, public + PAGE[72:])
        machine_.mem_protect(SNAPSHOT, len(PAGE), UC_PROT_READ)
        machine_.mem_protect(ARENA, SIZE, UC_PROT_READ | UC_PROT_WRITE)
        transitions.append('captured')
        return True

    cpu.hook_add(UC_HOOK_MEM_WRITE_PROT, freeze, begin=ARENA, end=ARENA + SIZE - 1)
    if corrupt:
        def inject(machine_, address, size, data):
            if transitions == ['captured']:
                if machine_.mem_read(ARENA + 23000, 5646) != signature:
                    raise AssertionError('expected complete signature before layer verification')
                machine_.mem_write(ARENA + 28645, bytes([signature[-1] ^ 1]))
                transitions.append('changed final path')

        layer = int(sys.argv[2], 16)
        cpu.hook_add(UC_HOOK_CODE, inject, begin=layer, end=layer)
    if call(cpu, 'checked_entry', ARENA, SNAPSHOT, *LAST, timeout=1800_000_000) != ARENA:
        raise AssertionError('last ticket: wrong return pointer')
    if transitions != (['captured', 'changed final path'] if corrupt else ['captured']):
        raise AssertionError(f'unexpected lifecycle: {transitions}')
    expected = bytearray(SIZE)
    stack = cpu.mem_read(STACK - 4096, 4096)
    print('Observed stack span:', len(stack.lstrip(b'\xa5')))
    if corrupt:
        expected[646] = 1
        check_memory(cpu, 'changed final path', expected, public + PAGE[72:])
        print('PASS changed final path during verification: full refusal wipe')
        return
    expected[23000:28646] = signature
    check_memory(cpu, 'last ticket', expected, public + PAGE[72:])
    actual = bytes(cpu.mem_read(ARENA + 23000, 5646))
    if not oracle.verify(public[:36], public[36:], actual):
        raise AssertionError('Python rejected emulated signature')
    print('PASS RV32 last ticket 340000, full arena, snapshot, upstream KAT and Python verify,',
          'signature SHA256', sha256(actual).hexdigest())


if __name__ == '__main__':
    if ARENA != 0x40000 or SYMBOLS['snapshot'] != SNAPSHOT:
        raise ValueError('wrong static buffer addresses')
    source, public, signature = restore(Path(sys.argv[1]))
    check_fill()
    check_copy(source)
    check_traps(source)
    check_refusals(source)
    for corrupt in (False, True):
        run_checked(source, public, signature, corrupt)
