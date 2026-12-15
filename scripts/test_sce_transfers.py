"""Offline regression: python3 -B scripts/test_sce_transfers.py"""

from pathlib import Path
import unittest
from unittest.mock import patch

import measure_sce_transfers as sce


class CalibrationTests(unittest.TestCase):
    def test_access_counts(self):
        for row, expected in [(sce.transfers(1), (50, 50, 9, 29)),
                              (sce.transfers(0, clears=1), (50, 0, 9, 22)),
                              (sce.transfers(0, inits=1), (0, 0, 0, 7))]:
            self.assertEqual((row['msg_words_written'], row['hout_words_read'],
                              row['control_writes'], row['control_reads_min']), expected)

    def test_source_drift(self):
        original = Path.read_bytes
        for name in sce.PINS:
            def changed(path):
                return original(path) + (b' ' if path == sce.ROOT / name else b'')

            with self.subTest(name=name), patch.object(Path, 'read_bytes', changed):
                with self.assertRaisesRegex(ValueError, 'calibration source changed'):
                    sce.check_sources()


class ProbeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.output, cls.trace = sce.phases.replay()
        cls.result = sce.report(cls.output, cls.trace)
        cls.model = cls.result['model']

    def test_signing(self):
        self.assertEqual(self.result['host_replay']['trace_sha256'], sce.phases.TRACE_SHA256)
        sign = self.model['sign_only']
        self.assertEqual(sign['sce_permute'], 82164)
        self.assertEqual(sign['msg_bytes_written'], 16432800)
        self.assertEqual(sign['hout_bytes_read'], 16432800)
        rows = self.model['sign_by_phase']
        self.assertEqual(rows['fors']['starts'], 34931)
        self.assertEqual(rows['path.5']['payload_bytes_both_directions'], 0)
        for key, total in sign.items():
            self.assertEqual(sum(row[key] for row in rows.values()), total, key)

    def test_marker_boundaries(self):
        before = self.model['before_A_kat_and_init']
        marked = self.model['A_to_B']
        whole = self.model['whole_probe']
        self.assertEqual((before['sce_init'], before['starts'], before['hout_words_read']), (2, 4, 150))
        self.assertEqual((marked['msg_bytes_written'], marked['hout_bytes_read']), (16433000, 16432800))
        self.assertEqual(whole['payload_bytes_both_directions'], 32867200)
        for key, total in whole.items():
            self.assertEqual(total, before[key] + marked[key], key)
            self.assertEqual(marked[key], self.model['sign_only'][key] + self.model['after_sign_before_B'][key], key)

    def test_order_matters_even_with_identical_totals(self):
        swap = {'phase path.5': 'phase path.10', 'phase path.10': 'phase path.5'}
        changed = [swap.get(event, event) for event in self.trace]
        with self.assertRaisesRegex(ValueError, 'ordered benchmark trace'):
            sce.report(self.output, changed)

    def test_no_transfer_measurement(self):
        measurement = self.result['measurement']
        self.assertIsNone(measurement['sce_access_counts'])
        self.assertIsNone(measurement['transfer_seconds'])
        self.assertIsNone(measurement['historical_marker_receipt']['phase_seconds'])


if __name__ == '__main__':
    unittest.main()
