from unicorn import UC_PROT_READ, UC_PROT_WRITE

from check import ARENA, SIZE, SYMBOLS, call, machine

SNAPSHOT = SYMBOLS['snapshot']
PAGE = 4096
OFFSETS = [*range(432, 450), *range(482, 536)]


def capture(cpu, source):
    public = bytes(source[offset] for offset in OFFSETS)
    guard = b'\xa5' * (PAGE - 72)
    cpu.mem_write(ARENA, source)
    cpu.mem_protect(ARENA, SIZE, UC_PROT_READ)
    cpu.mem_map(SNAPSHOT, PAGE, UC_PROT_READ | UC_PROT_WRITE)
    cpu.mem_write(SNAPSHOT, bytes(72) + guard)
    if call(cpu, 'l_LeanKey_Fast_capturePublic', ARENA, SNAPSHOT) != SNAPSHOT:
        raise ValueError('capture returned wrong snapshot pointer')
    cpu.mem_protect(SNAPSHOT, PAGE, UC_PROT_READ)
    if cpu.mem_read(ARENA, SIZE) != source or cpu.mem_read(SNAPSHOT, PAGE) != public + guard:
        raise ValueError('capture changed arena or wrote incorrect snapshot page')
    cpu.mem_protect(ARENA, SIZE, UC_PROT_READ | UC_PROT_WRITE)
    return public + guard


def main():
    cpu = machine()
    source = bytearray(1 + index % 251 for index in range(SIZE))
    source[646] = 0
    snapshot = capture(cpu, bytes(source))
    accepted = bytearray(SIZE)
    for start, stop in [(432, 450), (482, 536), (23000, 28646)]:
        accepted[start:stop] = source[start:stop]
    refused = bytearray(SIZE)
    refused[646] = 1

    def prepare(label, expected):
        cpu.mem_write(ARENA, bytes(source))
        if call(cpu, 'l_LeanKey_Fast_prepareFixed', ARENA, SNAPSHOT) != ARENA:
            raise ValueError(f'{label}: wrong arena pointer')
        if cpu.mem_read(ARENA, SIZE) != expected:
            raise ValueError(f'{label}: wrong arena contents')
        if cpu.mem_read(SNAPSHOT, PAGE) != snapshot:
            raise ValueError(f'{label}: snapshot changed')

    for offset in OFFSETS:
        source[offset] ^= 1
        prepare(f'changed offset {offset}', refused)
        source[offset] ^= 1
    for status in range(256):
        source[646] = status
        prepare(f'status {status}', refused if status else accepted)
    print('PASS RV32IMAC capturePublic/prepareFixed: read-only snapshot, 72 mutations, '
          '256 statuses, full arena and return checks')


if __name__ == '__main__':
    main()
