"""Mutation checks for the ELF-to-proof boundary. Requires offline/adapter.sh."""

from pathlib import Path
from struct import pack_into, unpack_from
from tempfile import TemporaryDirectory
import unittest

if __package__:
    from .validate_rv32_target import DEFAULT, extract
else:
    from validate_rv32_target import DEFAULT, extract


class MappingTests(unittest.TestCase):
    def setUp(self):
        self.raw = bytearray(DEFAULT.read_bytes())
        self.table, = unpack_from('<I', self.raw, 28)
        self.assertEqual(unpack_from('<I', self.raw, self.table)[0], 1)

    def reject(self, reason):
        with TemporaryDirectory() as folder:
            path = Path(folder) / 'mutant.elf'
            path.write_bytes(self.raw)
            with self.assertRaisesRegex(ValueError, reason):
                extract(path)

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


if __name__ == '__main__':
    unittest.main()
