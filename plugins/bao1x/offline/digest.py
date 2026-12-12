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

for bit in range(256):
    cpu.mem_write(ARENA + 3100, (1 << (255 - bit)).to_bytes(32, 'big'))
    expected = 1 << (3 - bit % 4) if bit < 144 else 0
    if call(cpu, 'l_LeanKey_Fast_digitSum', ARENA, 0, 0) != expected:
        raise AssertionError(f'wrong WOTS weight at {bit}')
print('PASS RV32 WOTS: 256 one-hot digest weights, including unused suffix')

pub = bytes(range(18))
seed = bytes(range(128, 160))
last = 0xffffffff
destination = 26186
for value, winner in ((0, None), (33, last - 1), (61, last)):
    message = value.to_bytes(18, 'big')
    state = bytearray(random.randbytes(SIZE))
    state[400:450] = seed + pub
    state[646] = 0
    state[700:758] = pub + oracle.adrs(1, 7, oracle.ENCODING, 23) + message
    cpu.mem_write(ARENA, bytes(state))
    if call(cpu, 'l_LeanKey_Fast_tryCounter', ARENA, 1, 7, 23, destination, last - 1) != ARENA:
        raise AssertionError('foreign WOTS buffer')
    actual = cpu.mem_read(ARENA, SIZE)
    for counter in (last - 1, last):
        digits = oracle.digits(pub, 1, 7, 23, message, oracle.be32(counter))
        if sum(digits) == oracle.T:
            if counter != winner:
                raise AssertionError('expected first success changed')
            starts = oracle.wots_secrets(pub, seed, 1, 7, 23)
            state[destination:destination + 652] = oracle.be32(counter) + b''.join(
                oracle.chain(pub, 1, 7, 23, index, start, 0, digits[index])
                for index, start in enumerate(starts))
            break
    else:
        if winner is not None:
            raise AssertionError('expected exhaustion changed')
        state[646] = 1
    if actual[400:700] != state[400:700] or actual[3888:] != state[3888:]:
        raise AssertionError(f'wrong WOTS output or frame: {value}')
    print(f'PASS RV32 WOTS: message={value} first={winner} flag={actual[646]}')

message = (65).to_bytes(36, 'big')
maximum = b'\xff' * 18
if oracle.digest(maximum, pub, bytes(18), message)[0] < 2**20:
    raise AssertionError('expected maximum candidate to miss')
wrapped = oracle.digest(bytes(18), pub, bytes(18), message)
if wrapped[0] >= 2**20:
    raise AssertionError('expected wrapped candidate to hit')
for attempt in (last, last - 1):
    state = bytearray(random.randbytes(SIZE))
    state[646] = 0
    state[700:832] = maximum + pub + bytes(18) + oracle.FRAME + message
    cpu.mem_write(ARENA, bytes(state))
    if call(cpu, 'l_LeanKey_Fast_selectF', ARENA, attempt) != ARENA:
        raise AssertionError('foreign randomizer buffer')
    if attempt == last:
        state[646] = 1
    else:
        state[700:718] = state[23000:23018] = bytes(18)
        if extract(cpu) != wrapped:
            raise AssertionError('wrong wrapped indices')
    state[578:610] = oracle.keccak256(bytes(state[700:832]))
    if cpu.mem_read(ARENA + 400, SIZE - 400) != state[400:]:
        raise AssertionError('wrong randomizer output or frame')
    print(f'PASS RV32 randomizer: attempt={attempt} flag={state[646]}')
