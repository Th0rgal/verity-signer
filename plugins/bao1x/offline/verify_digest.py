from random import Random

from check import ARENA, SIZE, call, machine, oracle


def verify(cpu, source, label):
    framed = source[23000:23018] + source[432:450] + source[482:500] + oracle.FRAME + source[500:536]
    expected = bytearray(source)
    expected[536:578] = oracle.FRAME
    expected[578:610] = oracle.keccak256(framed)
    expected[700:832] = framed
    cpu.mem_write(ARENA, source)
    if call(cpu, 'l_LeanKey_Fast_verifyDigestF', ARENA) != ARENA:
        raise AssertionError(f'{label}: wrong arena pointer')
    actual = cpu.mem_read(ARENA + 400, SIZE - 400)
    if actual != expected[400:]:
        offset = next(index for index, value in enumerate(actual, 400) if value != expected[index])
        raise AssertionError(f'{label}: arena[{offset}] = {actual[offset - 400]}, expected {expected[offset]}')


def main():
    cpu = machine()
    rng = Random(0x56455249)
    for case in range(66):
        source = bytearray(SIZE)
        for start, stop in [(432, 450), (482, 536), (23000, 28646)]:
            length = stop - start
            source[start:stop] = bytes([255 * case]) * length if case < 2 else rng.randbytes(length)
        verify(cpu, bytes(source), f'prepared {case}')

    for offset in [*range(23000, 23018), *range(432, 450), *range(482, 536)]:
        for bit in range(8):
            source[offset] ^= 1 << bit
            verify(cpu, bytes(source), f'offset {offset} bit {bit}')
            source[offset] ^= 1 << bit

    dirty = bytearray(rng.randbytes(SIZE))
    for status in range(256):
        dirty[646] = status
        verify(cpu, bytes(dirty), f'dirty arena status {status}')
    print('PASS RV32IMAC verifyDigestF: 66 prepared arenas, 720 one-bit mutations, '
          '256 dirty statuses, Python Keccak-256, staging, frame outside [0,400) and return')


if __name__ == '__main__':
    main()
