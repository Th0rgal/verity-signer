"""Offline TRANSACTION_TARGET.md hash boundaries, not proof or account validity."""

import unittest
from copy import deepcopy

if __package__:
    from . import check_frame_hash_vectors as vectors
else:
    import check_frame_hash_vectors as vectors


class FramePolicyTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.keccak = staticmethod(vectors.load_keccak())
        public_key = bytes(range(36))
        cls.claim = cls.keccak(public_key) + bytes(32)
        cls.proof = public_key + bytes(5646)
        data = cls.claim + cls.proof
        proof_frame = [b'\x03', b'', bytes(18) + b'\x81\xa3', [b'\x20', b''], b'', data]
        call = [b'\x02', b'', b'R' * 20, [b'\x10', b''], b'\x01', data]
        cls.tx = [b'\x01', [], b'\x07', b'S' * 20, [proof_frame, call], [b'\x09', b'\x02'], []]
        cls.original = vectors.hashes(cls.tx, cls.keccak)

    def check_change(self, changed, *, signed=True, witnessed=False):
        result = vectors.hashes(changed, self.keccak)
        self.assertEqual(result.preimage != self.original.preimage, signed)
        self.assertEqual(result.signature != self.original.signature, signed)
        self.assertEqual(result.digests != self.original.digests, witnessed)
        self.assertEqual(result.witness != self.original.witness, witnessed)
        self.assertNotEqual(result.transaction, self.original.transaction)
        return result

    def test_exact_elision(self):
        expected = deepcopy(self.tx)
        expected[4][0][5] = [self.claim, b'\x16\x32']
        preimage = b'\x06' + vectors.encode(expected)
        self.assertEqual(self.original.preimage, preimage)
        self.assertEqual(self.original.signature, self.keccak(preimage))
        self.assertEqual(self.original.digests, [self.keccak(self.proof)])

    def test_identical_data_in_proof_and_call(self):
        for index, mode in enumerate(('proof', 'call')):
            for offset in (0, 31, 32, 63, 64, 99, 100, 5745):
                with self.subTest(mode=mode, offset=offset):
                    changed = deepcopy(self.tx)
                    data = bytearray(changed[4][index][5])
                    data[offset] ^= 1
                    changed[4][index][5] = bytes(data)
                    witness_only = mode == 'proof' and offset >= 64
                    self.check_change(changed, signed=not witness_only, witnessed=witness_only)

    def test_proof_length(self):
        for proof, size in ((self.proof[:-1], b'\x16\x31'), (self.proof + b'\x00', b'\x16\x33')):
            with self.subTest(length=len(proof)):
                changed = deepcopy(self.tx)
                changed[4][0][5] = self.claim + proof
                result = self.check_change(changed, witnessed=True)
                self.assertEqual(vectors.decode_transaction(result.preimage)[4][0][5],
                                 [self.claim, size])

    def test_retained_fields(self):
        fields = {
            'chain': (0,), 'nonce': (2,), 'sender': (3,),
            'max fee': (5, 0), 'priority fee': (5, 1), 'call mode': (4, 1, 0),
        }
        for index, mode in enumerate(('proof', 'call')):
            for label, path in [('flags', (1,)), ('target', (2,)), ('execution', (3, 0)),
                                ('state', (3, 1)), ('value', (4,))]:
                fields[f'{mode} {label}'] = (4, index, *path)
        for label, path in fields.items():
            with self.subTest(field=label):
                changed = deepcopy(self.tx)
                parent = changed
                for index in path[:-1]:
                    parent = parent[index]
                value = parent[path[-1]]
                parent[path[-1]] = value[:-1] + bytes([value[-1] + 1]) if value else b'\x01'
                if label == 'call mode':
                    parent[path[-1]] = b'\x01'
                self.check_change(changed)

    def test_proof_mode_controls_elision(self):
        changed = deepcopy(self.tx)
        changed[4][0][0] = b'\x02'
        result = self.check_change(changed, witnessed=True)
        self.assertEqual(result.digests, [])
        self.assertEqual(result.preimage, b'\x06' + vectors.encode(changed))

    def test_frame_order(self):
        changed = deepcopy(self.tx)
        changed[4].reverse()
        self.check_change(changed)


if __name__ == '__main__':
    unittest.main()
