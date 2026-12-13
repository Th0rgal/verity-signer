"""Exercise boot1 discovery with temporary sysfs trees and no device opens."""

from pathlib import Path
import tempfile
import unittest

from run_chain_probe import find_boot


class BootDiscovery(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)

    def add_board(self, index, serial='KAX62A', product='Baochip-1x'):
        usb = self.root / f'3-{index}'
        interface = usb / 'interface'
        interface.mkdir(parents=True)
        tty = self.root / f'ttyACM{index}'
        tty.mkdir()
        (tty / 'device').symlink_to(interface)
        for field, value in zip(('idVendor', 'idProduct', 'serial', 'product', 'devnum'),
                                ('1d50', '6196', serial, product, '40')):
            (usb / field).write_text(value)
        return tty, (usb, product, '40')

    def test_renumbered_bootloader(self):
        self.add_board(0, serial='other')
        expected = self.add_board(1)
        (self.root / 'ttyACM2').mkdir()
        self.assertEqual(find_boot(self.root), expected)

    def test_wallet_is_not_bootloader(self):
        self.add_board(0, product='LeanKey PQ Wallet')
        with self.assertRaisesRegex(RuntimeError, 'found 0'):
            find_boot(self.root)

    def test_ambiguous_identity(self):
        self.add_board(0)
        self.add_board(1)
        with self.assertRaisesRegex(RuntimeError, 'found 2'):
            find_boot(self.root)


if __name__ == '__main__':
    unittest.main()
