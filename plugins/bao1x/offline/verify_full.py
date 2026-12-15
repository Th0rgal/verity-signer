from pathlib import Path
from random import Random
import sys

from check import ARENA, SIZE, STACK, call, machine, oracle


def fixture():
    root = Path(__file__).resolve().parents[3]
    sys.path.insert(0, str(root / 'scripts'))
    import gen_scheme_kat
    blocks = gen_scheme_kat.collect((root / 'refs/lean-sphincs/formal/Tests/Spec.lean').read_text())
    public, signature = [bytes.fromhex(''.join(blocks[name]['hex'])) for name in ('publicKey', 'signature')]
    arena = bytearray(SIZE)
    arena[432:450] = public[:18]
    arena[482:500] = public[18:]
    arena[500:536] = bytes(range(0xa0, 0xc4))
    arena[23000:28646] = signature
    return arena


def verify(cpu, source, label, valid):
    public = source[432:450] + source[482:500]
    expected = source[646] == 0 and oracle.verify(public, source[500:536], source[23000:28646])
    if expected != valid:
        raise AssertionError(f'{label}: unexpected Python verdict {expected}')
    cpu.mem_write(ARENA, source)
    result = call(cpu, 'l_LeanKey_Fast_verifyFullF', ARENA)
    if result != int(expected):
        raise AssertionError(f'{label}: returned {result}, expected {expected}')
    if expected:
        for start, stop in [(432, 450), (482, 536), (23000, 28646)]:
            if cpu.mem_read(ARENA + start, stop - start) != source[start:stop]:
                raise AssertionError(f'{label}: changed input in [{start}, {stop})')


def main():
    cpu = machine()
    cpu.mem_write(STACK - 4096, b'\xa5' * 4096)
    arena = fixture()
    verify(cpu, bytes(arena), 'prepared fixture', True)
    dirty = bytearray(Random(0x46554c4c).randbytes(SIZE))
    for start, stop in [(432, 450), (482, 536), (23000, 28646)]:
        dirty[start:stop] = arena[start:stop]
    dirty[646] = 0
    verify(cpu, bytes(dirty), 'dirty scratch', True)
    changes = [('seed', 432), ('root', 499), ('message', 535), ('randomizer', 23000),
               ('FORS opening', 23018), ('FORS path', 26185)]
    for layer, src in enumerate((26186, 26928, 27670)):
        changes.extend([(f'counter {layer}', src + 3), (f'chain {layer}', src + 651),
                        (f'path {layer}', src + 651 + 18 * oracle.LAYERS[layer])])
    for label, offset in changes:
        arena[offset] ^= 1
        verify(cpu, bytes(arena), label, False)
        arena[offset] ^= 1
    for status in range(1, 256):
        dirty[646] = status
        verify(cpu, bytes(dirty), f'status {status}', False)
    stack = cpu.mem_read(STACK - 4096, 4096)
    print(f'Stack watermark: {len(stack.lstrip(bytes([0xa5])))} bytes touched span')
    print(f'PASS RV32IMAC verifyFullF: 2 valid fixtures, {len(changes)} one-bit mutations, '
          '255 nonzero statuses, Python verify, preserved public inputs and signature on success')


if __name__ == '__main__':
    main()
