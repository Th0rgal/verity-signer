from random import Random

from check import ARENA, SIZE, STACK, call, machine, oracle
from verify_full import fixture


def verify(cpu, source, label, valid):
    public = source[432:450] + source[482:500]
    signature = source[23000:28646]
    accepted = source[646] == 0 and oracle.verify(public, source[500:536], signature)
    if accepted != valid:
        raise AssertionError(f'{label}: unexpected Python verdict {accepted}')
    expected = bytearray(SIZE)
    if accepted:
        expected[23000:28646] = signature
    else:
        expected[646] = 1
    cpu.mem_write(ARENA, source)
    if call(cpu, 'l_LeanKey_Fast_verifySealF', ARENA) != ARENA:
        raise AssertionError(f'{label}: wrong arena pointer')
    actual = cpu.mem_read(ARENA, SIZE)
    if actual != expected:
        offset = next(index for index in range(SIZE) if actual[index] != expected[index])
        raise AssertionError(f'{label}: arena[{offset}] = {actual[offset]}, expected {expected[offset]}')


def main():
    cpu = machine()
    cpu.mem_write(STACK - 4096, b'\xa5' * 4096)
    arena = fixture()
    verify(cpu, bytes(arena), 'prepared fixture', True)
    dirty = bytearray(Random(0x5345414c).randbytes(SIZE))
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
        dirty[offset] ^= 1
        verify(cpu, bytes(dirty), label, False)
        dirty[offset] ^= 1
    for status in range(1, 256):
        dirty[646] = status
        verify(cpu, bytes(dirty), f'status {status}', False)
    stack = cpu.mem_read(STACK - 4096, 4096)
    print(f'Stack watermark: {len(stack.lstrip(bytes([0xa5])))} bytes touched span')
    print(f'PASS RV32IMAC verifySealF: 2 valid fixture runs, {len(changes)} one-bit mutations, '
          f'255 nonzero statuses, Python verify, exact {SIZE}-byte arena and return pointer')


if __name__ == '__main__':
    main()
