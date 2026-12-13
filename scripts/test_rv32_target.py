"""Mutation checks for the ELF-to-proof boundary. Requires offline/adapter.sh."""

import hashlib
from pathlib import Path
from struct import pack_into, unpack_from
from tempfile import TemporaryDirectory
import unittest

if __package__:
    from .validate_rv32_target import DEFAULT, extract, extract_readonly
else:
    from validate_rv32_target import DEFAULT, extract, extract_readonly


class MappingTests(unittest.TestCase):
    def setUp(self):
        self.raw = bytearray(DEFAULT.read_bytes())
        self.table, = unpack_from('<I', self.raw, 28)
        self.assertEqual(unpack_from('<I', self.raw, self.table)[0], 1)

    def reject(self, reason, extractor=extract, *args):
        with TemporaryDirectory() as folder:
            path = Path(folder) / 'mutant.elf'
            path.write_bytes(self.raw)
            with self.assertRaisesRegex(ValueError, reason):
                extractor(path, *args)

    def test_writable_text(self):
        pack_into('<I', self.raw, self.table + 24, 7)
        self.reject('identity-mapped RX')

    def test_physical_alias(self):
        pack_into('<I', self.raw, self.table + 12, 0x61000000)
        self.reject('identity-mapped RX')

    def test_duplicate_mapping(self):
        self.raw[self.table + 32:self.table + 64] = self.raw[self.table:self.table + 32]
        self.reject('ambiguous')

    def test_return_in_zero_fill(self):
        _, _, start, _ = extract(DEFAULT)
        offset, = unpack_from('<I', self.raw, self.table + 4)
        pack_into('<I', self.raw, self.table + 16, start - offset + 5)
        self.reject('identity-mapped RX')

    def test_wrapping_mapping(self):
        pack_into('<I', self.raw, self.table + 20, 0xffffffff)
        self.reject('extent')

    def test_readonly_tables(self):
        for addr, offset, expected in [
                (0x60074354, 0x14194, '511d4efb62c278e0b6603acfdc20aa7105856ec3e090650e50019913e55a885f'),
                (0x600743ac, 0x141ec, '47ed0e1869b3e409c81e562e9c11a0ade2381c0a994728db1cc531b0e2ec45b1')]:
            with self.subTest(addr=addr):
                digest, address, start, payload = extract_readonly(DEFAULT, addr, 88)
                self.assertEqual((digest, address, start), (hashlib.sha256(self.raw).hexdigest(), addr, offset))
                self.assertEqual(payload, self.raw[offset:offset + 88])
                self.assertEqual(hashlib.sha256(payload).hexdigest(), expected)

    def test_readonly_invalid_range(self):
        for addr, length in [(-4, 4), (0x60074356, 4), (0x60074354, 0),
                             (0x60074354, -4), (0x60074354, 86), (0xfffffffc, 8)]:
            with self.subTest(addr=addr, length=length):
                self.reject('address or length', extract_readonly, addr, length)

    def test_readonly_requires_exact_permissions(self):
        for flags in (5, 6, 7):
            with self.subTest(flags=flags):
                pack_into('<I', self.raw, self.table + 32 + 24, flags)
                self.reject('identity-mapped read-only', extract_readonly, 0x60074354, 88)

    def test_readonly_partial_alias(self):
        # A second PT_LOAD overlaps only the final byte, in either address space.
        for virtual, physical in [(0x600743ab, 0x600743ab), (0x600743ab, 0x62000000),
                                  (0x62000000, 0x600743ab)]:
            with self.subTest(virtual=virtual, physical=physical):
                pack_into('<8I', self.raw, self.table + 64, 1, 0, virtual, physical, 1, 1, 4, 1)
                self.reject('identity-mapped read-only', extract_readonly, 0x60074354, 88)

    def test_readonly_duplicate_mapping(self):
        self.raw[self.table + 64:self.table + 96] = self.raw[self.table + 32:self.table + 64]
        self.reject('ambiguous', extract_readonly, 0x60074354, 88)

    def test_readonly_file_alias(self):
        pack_into('<8I', self.raw, self.table + 64, 1, 0x141eb, 0x62000000, 0x62000000, 1, 1, 6, 1)
        self.reject('ambiguous', extract_readonly, 0x60074354, 88)

    def test_readonly_nonidentity(self):
        pack_into('<I', self.raw, self.table + 32 + 12, 0x62000000)
        self.reject('identity-mapped read-only', extract_readonly, 0x60074354, 88)

    def test_readonly_missing_or_partial_file_bytes(self):
        self.reject('missing', extract_readonly, 0x62000000, 88)
        pack_into('<I', self.raw, self.table + 32 + 16, 0x80 + 87)
        self.reject('identity-mapped read-only', extract_readonly, 0x60074354, 88)

    def test_readonly_unaligned_file_offset(self):
        pack_into('<I', self.raw, self.table + 32 + 4, 0x14115)
        self.reject('unaligned', extract_readonly, 0x60074354, 88)

    def test_readonly_checks_unrelated_load_extents(self):
        pack_into('<I', self.raw, self.table + 64 + 20, 0xffffffff)
        self.reject('extent', extract_readonly, 0x60074354, 88)


if __name__ == '__main__':
    unittest.main()
