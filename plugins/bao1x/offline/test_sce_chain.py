"""Host-only transfer regression for the 58-byte Fast.chainF region."""

import ctypes as ct
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
REF = HERE.parents[2] / 'refs/lean-sphincs'
subprocess.run(['sha256sum', '--check', '--quiet', 'SHA256SUMS'], cwd=REF, check=True)
sys.path.insert(0, str(REF / 'evm'))
import sphincs

Write = ct.CFUNCTYPE(None, ct.c_uint, ct.c_uint32)
Check = ct.CFUNCTYPE(ct.c_int)
Read = ct.CFUNCTYPE(ct.c_uint32, ct.c_uint)


class IO(ct.Structure):
    _fields_ = [('write', Write), ('run', Check), ('read', Read), ('idle', Check)]


class Engine:
    def __init__(self):
        self.msg = [0xdeadbeef] * 50
        self.writes = []
        self.reads = []
        self.blocks = []
        self.fail_run = self.fail_idle = self.idles = 0
        self.clobber = False
        self.io = IO(Write(self.write), Check(self.run), Read(self.read), Check(self.idle))

    def write(self, index, value):
        self.writes.append(index)
        self.msg[index] = value

    def run(self):
        lanes = [high << 32 | low for high, low in zip(self.msg[::2], self.msg[1::2])]
        self.blocks.append(struct.pack('<25Q', *lanes))
        if len(self.blocks) == self.fail_run:
            return 0
        self.hout = sphincs.keccak_f(lanes)
        if self.clobber:
            self.msg[0] ^= 1
        return 1

    def read(self, index):
        self.reads.append(index)
        lane = self.hout[index // 2]
        return lane & 0xffffffff if index % 2 else lane >> 32

    def idle(self):
        self.idles += 1
        return self.idles != self.fail_idle


class ChainTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        library = Path(temp.name) / 'chain.so'
        subprocess.run([os.environ.get('CC', 'cc'), '-std=c99', '-Wall', '-Wextra',
                        '-Werror', '-O2', '-shared', '-fPIC', '-DLEANKEY_OFFLINE_SCE_CHAIN',
                        HERE / 'sce_chain.c', '-o', library], check=True)
        cls.chain = ct.CDLL(str(library)).sce_chain_candidate
        cls.chain.argtypes = [ct.POINTER(IO), ct.POINTER(ct.c_uint8), ct.c_uint, ct.c_uint]
        cls.chain.restype = ct.c_int

    def exercise(self, engine, start, stop, seed=0, success=True):
        key = bytes(range(seed, seed + 18))
        fields = (2, 0x123456789abc, 17, 35)
        value = bytes(reversed(key))
        initial = key + sphincs.adrs(2, fields[1], sphincs.CHAIN, 17, 35, 0xffffffff) + value
        buf = (ct.c_uint8 * 60).from_buffer_copy(b'<' + initial + b'>')
        region = ct.cast(ct.byref(buf, 1), ct.POINTER(ct.c_uint8))
        self.assertEqual(self.chain(engine.io, region, start, stop), int(success))
        expected = initial
        if success and start < stop:
            expected = initial[:36] + sphincs.be32(stop - 1) + sphincs.chain(
                key, *fields, value, start, stop)
        return bytes(buf), b'<' + expected + b'>'

    def test_all_intervals(self):
        for start in range(16):
            for stop in range(start, 16):
                with self.subTest(start=start, stop=stop):
                    engine = Engine()
                    actual, expected = self.exercise(engine, start, stop, start + stop)
                    self.assertEqual(actual, expected)
                    count = stop - start
                    self.assertEqual(len(engine.blocks), count)
                    self.assertEqual(engine.idles, count * 2)
                    self.assertEqual(engine.reads, [1, 0, 3, 2, 5] * count)
                    indices = list(range(50)) + list(range(9, 15)) * (count - 1) if count else []
                    self.assertEqual(engine.writes, [index ^ 1 for index in indices])
                    value = bytes(reversed(range(start + stop, start + stop + 18)))
                    for step, block in enumerate(engine.blocks, start):
                        data = expected[1:37] + sphincs.be32(step) + value
                        self.assertEqual(block, data + b'\x01' + bytes(76) + b'\x80' + bytes(64))
                        value = sphincs.keccak256(data)[:18]

    def test_residency_control(self):
        engine = Engine()
        engine.clobber = True
        self.assertNotEqual(*self.exercise(engine, 0, 2))
        engine.clobber = False
        self.assertEqual(*self.exercise(engine, 3, 15, seed=99))

    def test_failure_does_not_publish(self):
        for fail_run, fail_idle, writes, reads in [(0, 1, 0, 0), (2, 0, 56, 5), (0, 4, 56, 10)]:
            engine = Engine()
            engine.fail_run, engine.fail_idle = fail_run, fail_idle
            self.assertEqual(*self.exercise(engine, 0, 15, success=False))
            self.assertEqual((len(engine.writes), len(engine.reads)), (writes, reads))

    def test_reject_invalid_bounds(self):
        for start, stop in [(5, 4), (0, 16), (16, 16)]:
            engine = Engine()
            self.assertEqual(*self.exercise(engine, start, stop, success=False))
            self.assertFalse(engine.idles or engine.writes or engine.blocks or engine.reads)


if __name__ == '__main__':
    unittest.main()
