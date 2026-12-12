"""Exercise the pinned reference's rejection paths without generating a private key."""

import unittest
from unittest.mock import patch

from scheme_kat import REFS, load

oracle = load("sphincs", REFS / "evm" / "sphincs.py")
seed = bytes(range(0x80, 0xA0))
message = bytes(range(0xA0, 0xC4))
node = bytes(oracle.N)
key = (seed, node, bytes(32), node, oracle.STANDARD, [], [])


class OracleBoundaries(unittest.TestCase):
    def test_bad_key_inputs(self):
        for invalid in (seed[:-1], seed + b"\x00"):
            with self.assertRaises(ValueError):
                oracle.keygen(invalid, oracle.STANDARD)
        with self.assertRaises(ValueError):
            oracle.keygen(seed, 9)

    def test_bad_message(self):
        for invalid in (b"", message[:-1], message + b"\x00"):
            self.assertIsNone(oracle.sign(key, invalid))

    def test_randomizer_wrap_and_first_match(self):
        outside = 1 << (sum(oracle.LAYERS[:2]) + oracle.STANDARD)
        with patch.object(oracle, "ATTEMPTS", 3), patch.object(
            oracle, "digest", side_effect=[(outside, []), (0, [])]
        ) as digest:
            result = oracle.randomizer(node, node, oracle.STANDARD, message, 2 ** (8 * oracle.N) - 1)
            self.assertEqual(result, (node, 0, []))
            self.assertEqual([call.args[0] for call in digest.call_args_list], [b"\xff" * oracle.N, node])

    def test_randomizer_exhaustion(self):
        with patch.object(oracle, "ATTEMPTS", 0):
            self.assertIsNone(oracle.sign(key, message))

    def test_wots_exhaustion(self):
        for layer in range(3):
            with self.subTest(layer=layer), patch.object(oracle, "ATTEMPTS", 2), patch.object(
                oracle, "digits", return_value=[0] * oracle.V
            ) as digits:
                self.assertIsNone(oracle.wots_sign(node, seed, layer, 0, 0, node))
                self.assertEqual([call.args[-1] for call in digits.call_args_list],
                                 [oracle.be32(0), oracle.be32(1)])


if __name__ == "__main__":
    unittest.main()
