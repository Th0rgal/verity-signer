"""Offline regression: python3 -B scripts/test_signer_phases.py"""

import unittest

from measure_signer_phases import TRACE_SHA256, attribute, replay, report


class TraceTests(unittest.TestCase):
    def test_rate_boundaries(self):
        for size, output, permutations in [(135, 136, 1), (136, 137, 3), (72, 18432, 136)]:
            trace = ['phase fors', f'sponge 31 {size} {output}'] + ['permute'] * permutations
            self.assertEqual(attribute(trace)['by_input_bytes'], {size: permutations})

    def test_reject_incomplete_or_unattributed(self):
        for trace in [[], ['permute'], ['phase fors', 'permute'],
                      ['phase fors', 'sponge 1 136 18', 'permute'],
                      ['phase fors', 'sponge 1 58 18', 'phase randomizer']]:
            with self.subTest(trace=trace), self.assertRaises(ValueError):
                attribute(trace)

    def test_reject_unknown_phase_or_bad_copy(self):
        for event in ['phase unknown', 'phase wots_values.0.maybe', 'copy -1', 'copy 65537']:
            with self.subTest(event=event), self.assertRaises(ValueError):
                attribute(['phase fors', event, 'sponge 1 58 18', 'permute'])


class SignerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.output, cls.trace = replay()
        cls.result = report(cls.output, cls.trace)

    def test_reference_receipt(self):
        self.assertEqual(self.result['trace_sha256'], TRACE_SHA256)
        sign = self.result['sign']
        self.assertEqual(sign['by_input_bytes'], {
            58: 51964, 62: 10213, 72: 2511, 76: 16430, 128: 1, 132: 658, 328: 3, 688: 384,
        })
        self.assertEqual(sign['permutations'], 82164)
        self.assertEqual(self.result['verify_python_reference']['permutations'], 829)

    def test_phase_partition(self):
        phases = self.result['sign']['phases']
        expected = {'randomizer': 1, 'index_search': 658, 'fors': 34931,
                    'path.5': 0, 'path.10': 0, 'surrogate': 0}
        signature = self.output[37090:]
        for layer, offset in enumerate((3186, 3928, 4670)):
            counter = int.from_bytes(signature[offset:offset + 4], 'big')
            expected[f'wots_counter.{layer}'] = counter + 1
            expected[f'wots_sign.{layer}'] = 345
            if layer < 2:
                expected[f'wots_pk.{layer}'] = 17632
                expected[f'merkle.{layer}'] = 31
        self.assertEqual({name: row['permutations'] for name, row in phases.items()}, expected)
        self.assertEqual(phases['fors']['31:72:18432'], 16)
        self.assertEqual(phases['path.5']['copy_bytes'], 180)
        self.assertEqual(phases['path.10']['copy_bytes'], 180)
        self.assertEqual(phases['surrogate']['copy_bytes'], 144)
        self.assertEqual(self.result['sign']['sponges'], 79414)

    def test_reject_missing_complete_group(self):
        start = self.trace.index('sponge 31 72 18432')
        self.assertEqual(self.trace[start + 1:start + 137], ['permute'] * 136)
        with self.assertRaisesRegex(ValueError, 'benchmark counts'):
            report(self.output, self.trace[:start] + self.trace[start + 137:])

    def test_reject_mislabeled_randomizer(self):
        changed = self.trace.copy()
        changed[changed.index('phase randomizer')] = 'phase fors'
        with self.assertRaisesRegex(ValueError, 'phase partition'):
            report(self.output, changed)

    def test_reject_equal_total_phase_swaps(self):
        for first, second in [('wots_values.0.true', 'wots_values.1.true'),
                              ('wots_values.0.false', 'wots_values.1.false'),
                              ('merkle.0', 'merkle.1'), ('path.5', 'path.10')]:
            with self.subTest(first=first, second=second):
                swap = {f'phase {first}': f'phase {second}', f'phase {second}': f'phase {first}'}
                changed = [swap.get(event, event) for event in self.trace]
                self.assertEqual(attribute(changed), self.result['sign'])
                with self.assertRaisesRegex(ValueError, 'ordered benchmark trace'):
                    report(self.output, changed)

    def test_reject_equal_cost_sponge_shapes(self):
        for replacement in ['sponge 31 128 18', 'sponge 1 128 19']:
            with self.subTest(replacement=replacement):
                changed = self.trace.copy()
                changed[changed.index('sponge 1 128 18')] = replacement
                with self.assertRaisesRegex(ValueError, 'ordered benchmark trace'):
                    report(self.output, changed)

    def test_reject_missing_surrogate_copy(self):
        self.assertEqual(self.trace[-2:], ['phase surrogate', 'copy 144'])
        with self.assertRaisesRegex(ValueError, 'surrogate'):
            report(self.output, self.trace[:-1])

    def test_evidence_separation(self):
        estimate = self.result['sce_estimate']
        self.assertEqual(sum(estimate['phase_state_bytes_each_direction'].values()), 16432800)
        silicon = self.result['silicon_receipt']
        self.assertIsNone(silicon['phase_seconds'])
        self.assertIsNone(silicon['end_to_end_seconds'])

    def test_corrupt_artifacts(self):
        for position in (0, len(self.output) - 1):
            corrupt = bytearray(self.output)
            corrupt[position] ^= 1
            with self.assertRaises(ValueError):
                report(corrupt, self.trace)


if __name__ == '__main__':
    unittest.main()
