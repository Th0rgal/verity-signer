from random import Random
import sys

from check import ARENA, SIZE, call, machine, oracle


def column_root(source, tree, leaf, column, selected):
    start = 23018 + 198 * column
    secret, *path = oracle.chunks(source[start:start + 198], 18)
    node = oracle.fors_node(source[432:450], tree, leaf, column)
    return oracle.climb(node(0, selected, secret), selected, path, node)


def check_frame(actual, source, case, regions):
    for start, stop in regions:
        if actual[start:stop] != source[start:stop]:
            offset = next(index for index in range(start, stop) if actual[index] != source[index])
            raise AssertionError(f'{case}: arena[{offset}] changed from {source[offset]} to {actual[offset]}')


def verify(cpu, source, tree, leaf, column, label):
    bits = int.from_bytes(source[578:598], 'big')
    selected = (bits >> (150 - 10 * column)) & 1023
    root = column_root(source, tree, leaf, column, selected)

    case = f'{label} column={column} selected={selected}'
    cpu.mem_write(ARENA, source)
    if call(cpu, 'l_LeanKey_Fast_verifyForsColumn', ARENA, tree, leaf, column) != ARENA:
        raise AssertionError(f'{case}: wrong arena pointer')
    actual = cpu.mem_read(ARENA, SIZE)
    if actual[4096:4114] != root:
        raise AssertionError(f'{case}: root {actual[4096:4114].hex()} != {root.hex()}')
    check_frame(actual, source, case, [(400, 700), (776, 4096), (4114, SIZE)])
    return root


def check_columns():
    cpu = machine()
    rng = Random(0x464F5253)
    for column in range(16):
        source = bytearray(rng.randbytes(SIZE))
        source[646] = 0
        shift = 150 - 10 * column
        other = int.from_bytes(source[578:598], 'big') & ~(1023 << shift)
        for selected, tree, leaf in [(0, 0, 0), (1023, 0xffffffff, 0xffffffff),
                                     (0x155, 0x7fffff, 31), (0x2aa, 0x123456, 13)]:
            source[578:598] = (other | (selected << shift)).to_bytes(20, 'big')
            baseline = verify(cpu, bytes(source), tree, leaf, column, 'boundary/mixed')

        for part in range(11):
            offset = 23018 + 198 * column + 18 * part + rng.randrange(18)
            source[offset] ^= 1
            changed = verify(cpu, bytes(source), tree, leaf, column, f'changed opening part {part}')
            if changed == baseline:
                raise AssertionError(f'unchanged root for column {column} mutation at {offset}')
            source[offset] ^= 1

    dirty = bytearray(rng.randbytes(SIZE))
    for status in range(256):
        dirty[646] = status
        verify(cpu, bytes(dirty), rng.getrandbits(32), rng.getrandbits(32), status % 16, f'status {status}')
    print('PASS RV32IMAC verifyForsColumn: 16 columns, 64 boundary/mixed cases, 176 opening mutations, '
          '256 dirty statuses, Python fors_node/climb, frame, root and return')


def check_full():
    cpu = machine()
    rng = Random(0x464F525346)
    cases = [('zero', bytes(20), 0, 0, 0),
             ('ones', b'\xff' * 20, 0xffffffff, 0xffffffff, 255),
             ('alternating', b'\x55\xaa' * 10, 0x7fffff, 31, 1),
             ('mixed', rng.randbytes(20), 0x123456, 13, 0xa5),
             ('ramp', bytes(range(20)), 0x80000000, 0x80000000, 0)]
    for case, digest, tree, leaf, status in cases:
        arena = bytearray(rng.randbytes(SIZE))
        arena[578:598] = digest
        arena[646] = status
        source = bytes(arena)
        bits = int.from_bytes(digest, 'big')
        indices = [(bits >> (150 - 10 * column)) & 1023 for column in range(16)]
        public_key = oracle.fors_pk_from_sig(source[432:450], tree, leaf, indices, source[23018:26186])
        roots = b''.join(column_root(source, tree, leaf, column, selected)
                         for column, selected in enumerate(indices))
        cpu.mem_write(ARENA, source)
        if call(cpu, 'l_LeanKey_Fast_verifyForsF', ARENA, tree, leaf) != ARENA:
            raise AssertionError(f'{case}: wrong arena pointer')
        actual = cpu.mem_read(ARENA, SIZE)
        for offset, expected in [(610, public_key), (4096, roots[-18:]), (22528, roots)]:
            if actual[offset:offset + len(expected)] != expected:
                raise AssertionError(f'{case}: FORS output mismatch at {offset}')
        check_frame(actual, source, case, [(400, 610), (628, 700), (1028, 4096),
                                          (4114, 22528), (22816, SIZE)])
    print(f'PASS RV32IMAC verifyForsF: {len(cases)} cases, Python fors_pk_from_sig, '
          '16 saved roots and last root per case, frame and return')


if __name__ == '__main__':
    {'verifyForsColumn': check_columns, 'verifyForsF': check_full}[sys.argv[1]]()
