"""Regression controls for linked firmware symbol listings. No device required."""
from pathlib import Path
import subprocess
import unittest

GATE = Path(__file__).with_name('check_image.awk')
START = '60060300 T _start\n'


class ImageSymbols(unittest.TestCase):
    def check(self, listing, accepted, extra=''):
        result = subprocess.run(['awk', '-v', f'extra={extra}', '-f', str(GATE)],
                                input=listing, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0 if accepted else 1, result.stderr)

    def test_normal(self):
        self.check(START + '60060340 t freeze\n61000000 B arena\n', True)

    def test_disallowed(self):
        for name in ['malloc', 'calloc', 'realloc', 'free', 'free.1', '__wrap_free',
                     'lean_alloc_ctor', 'lean_apply_1']:
            with self.subTest(name=name):
                self.check(START + f'60060340 T {name}\n', False)

    def test_incomplete(self):
        for listing in ['', START * 2, START + ' U unknown\n', START + 'bad record\n']:
            with self.subTest(listing=listing):
                self.check(listing, False)

    def test_probe_filter(self):
        listing = START + '60060340 T journal_read\n'
        self.check(listing, True)
        self.check(listing, False, 'storage_|journal_')


if __name__ == '__main__':
    unittest.main()
