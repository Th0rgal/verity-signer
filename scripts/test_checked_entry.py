"""Offline extraction controls: python3 scripts/test_checked_entry.py chain.elf"""

from hashlib import sha256
from pathlib import Path
from struct import pack_into
import sys
from unittest.mock import patch

import check_checked_entry as checker


ENTRY_OFFSET = 0x1010
TARGET_OFFSET = 0x668e
RX_HEADER = 52 + 2 * 32
TEXT_HEADER = 0x10728 + 40
SYMTAB = 0xa6c0
RANGES = ((ENTRY_OFFSET, 42), (TARGET_OFFSET, 28), (0x66aa, 38), (0x671c, 32),
          (0x673c, 14), (0x674a, 30), (0x6768, 28), (0x6784, 26), (0x679e, 20), (0x67b2, 22),
          (0x1000, 16), (0x66d0, 12), (0x66dc, 16), (0xa530, 28), (0xa54c, 12),
          (0x66ec, 18), (0x66fe, 30), (0x67d8, 252), (0x68d4, 428), (0x6a80, 456), (0x6c48, 12),
          (0x6c54, 380))


def mutations(image):
    def field(offset, value, fmt='<I'):
        raw = bytearray(image)
        pack_into(fmt, raw, offset, value)
        return bytes(raw)

    for offset, _ in RANGES:
        yield f'changed code at {offset:#x}', field(offset, image[offset] ^ 1, 'B'), None
    yield 'last context byte', field(0x68d3, image[0x68d3] ^ 1, 'B'), None
    yield 'last staging byte', field(0x6a7f, image[0x6a7f] ^ 1, 'B'), None
    yield 'last payload byte', field(0x6c47, image[0x6c47] ^ 1, 'B'), None
    yield 'last clear call byte', field(0x6c53, image[0x6c53] ^ 1, 'B'), None
    yield 'last absorb byte', field(0x6dcf, image[0x6dcf] ^ 1, 'B'), None
    for label, offset in [('absorb pack lbu', 0x6c68), ('absorb xor seqz', 0x6ca8),
                          ('absorb store byte', 0x6cdc), ('absorb loop beq', 0x6d16),
                          ('absorb permute arg', 0x6dc2), ('absorb permute jal', 0x6dcc)]:
        yield label, field(offset, image[offset] ^ 4, 'B'), None
    for delta in (40, 41):
        yield f'rejection byte +{delta}', field(ENTRY_OFFSET + delta, 1, 'B'), '0000 rejection'

    header = 'expected RV32IMAC'
    yield 'ELF type', field(16, 3, '<H'), header
    yield 'machine', field(18, 3, '<H'), header
    yield 'entry PC', field(24, 0x10012), header
    yield 'ELF flags', field(36, 0), header
    yield 'writable text', field(TEXT_HEADER + 8, 7), 'expected executable .text'

    for name, index in [('checked_entry', 943), ('l_LeanKey_Fast_completeCheckedF', 6),
                        ('lean_native_rt_dec', 2), ('__wrap_memset', 945)]:
        symbol = SYMTAB + 16 * index
        for label, delta, mask in [('address', 4, 2), ('size', 8, 1), ('binding', 12, 16),
                                   ('type', 12, 1), ('visibility', 13, 2), ('section', 14, 3)]:
            offset = symbol + delta
            yield f'{name} {label}', field(offset, image[offset] ^ mask, 'B'), f'unexpected {name} placement'

    entry_mapping = 'checked_entry is not file-backed'
    yield 'shifted text offset', field(TEXT_HEADER + 16, 0x1002), entry_mapping
    yield 'non-executable load', field(RX_HEADER + 24, 4), entry_mapping
    yield 'short entry mapping', field(RX_HEADER + 16, 0x10 + 42 - 1), entry_mapping
    yield ('short target mapping', field(RX_HEADER + 16, 0x568e + 16034 - 1),
           'l_LeanKey_Fast_completeCheckedF is not file-backed')
    yield 'short fill mapping', field(RX_HEADER + 16, 0x9530 + 40), '__wrap_memset is not file-backed'
    invalid_load = 'invalid static load range or permissions'
    yield 'nonidentity load', field(RX_HEADER + 12, 0x11000), invalid_load
    yield 'writable executable load', field(RX_HEADER + 24, 7), invalid_load
    yield 'truncated program headers', image[:52 + 6 * 32 - 1], 'invalid program header table'
    yield 'truncated entry', image[:ENTRY_OFFSET + 41], invalid_load
    yield 'truncated target', image[:TARGET_OFFSET + 16033], invalid_load


def check(image):
    if checker.extract(image) != tuple(image[start:start + size] for start, size in RANGES):
        raise AssertionError('unexpected checked_entry slice boundaries')
    for name, size in [('context', 252), ('staging', 428), ('payload', 456), ('clear_call', 12),
                       ('absorb', 380)]:
        for pc in (checker.TARGET - 1, checker.TARGET + checker.TARGET_SIZE - size + 1):
            with patch.object(checker, name.upper(), pc):
                try:
                    checker.extract(image)
                except ValueError as error:
                    if f'{name} outside completeCheckedF' not in str(error):
                        raise
                else:
                    raise AssertionError(f'out-of-target {name} accepted at {pc:#x}')
    count = 0
    for label, mutant, reason in mutations(image):
        expected = reason or 'unexpected checked_entry ELF hash'
        digest = sha256(mutant).hexdigest() if reason else checker.DIGEST
        with patch.object(checker, 'DIGEST', digest):
            try:
                checker.extract(mutant)
            except ValueError as error:
                if expected not in str(error):
                    raise AssertionError(f'{label}: expected {expected}, got {error}') from error
            else:
                raise AssertionError(f'{label}: mutant accepted')
        count += 1
    print(f'PASS checked_entry: pinned ELF accepted, {count} mutants rejected')


if __name__ == '__main__':
    check(Path(sys.argv[1]).read_bytes())
