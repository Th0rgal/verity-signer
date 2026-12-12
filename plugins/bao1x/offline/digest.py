from random import Random

from check import ARENA, SIZE, call, machine, oracle


def extract(cpu):
    tree = call(cpu, 'l_LeanKey_Fast_indexF', ARENA)
    columns = [call(cpu, 'l_LeanKey_Fast_forsIndex', ARENA, column) for column in range(16)]
    return tree, columns


cpu = machine()
random = Random(0x53485058)
for case in range(66):
    raw = bytes([255 * case]) * 90 if case < 2 else random.randbytes(90)
    fields = raw[:18], raw[18:36], raw[36:54], raw[54:]
    framed = raw[:54] + oracle.FRAME + raw[54:]
    state = bytearray(random.randbytes(SIZE))
    state[700:832] = framed
    cpu.mem_write(ARENA, bytes(state))
    if call(cpu, 'l_LeanKey_Fast_digestAt', ARENA, 700, 132, 578) != ARENA:
        raise AssertionError('digest returned a foreign buffer')
    state[578:610] = oracle.keccak256(framed)
    if extract(cpu) != oracle.digest(*fields) or cpu.mem_read(ARENA + 400, SIZE - 400) != state[400:]:
        raise AssertionError(f'wrong digest, index or frame at case {case}')
print('PASS RV32 digest: 66 framed inputs, Python hash, all 17 indices and untouched bytes')

for bit in range(256):
    cpu.mem_write(ARENA + 578, (1 << (255 - bit)).to_bytes(32, 'big'))
    tree, columns = extract(cpu)
    expected = [0] * 16
    if bit < 160:
        expected[bit // 10] = 1 << (9 - bit % 10)
    leaf = 1 << (188 - bit) if 161 <= bit <= 183 else 1 << (191 - bit) if 187 <= bit <= 191 else 0
    if tree != leaf or columns != expected:
        raise AssertionError(f'wrong bit routing at {bit}')
print('PASS RV32 digest: 256 one-hot inputs including discarded bits and every column boundary')
