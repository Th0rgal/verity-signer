"""Exercise the CLI against a pseudo-terminal, never a hardware port."""

import os
import fcntl
from pathlib import Path
import pty
import select
import subprocess
import sys
import tempfile
import termios
import tty
import unittest

if __package__:
    from .gen_scheme_kat import collect
    from .scheme_kat import REFS
else:
    from gen_scheme_kat import collect
    from scheme_kat import REFS


CLI = Path(__file__).with_name("device_sign.py")
BLOCKS = collect((REFS / "formal/Tests/Spec.lean").read_text())
KEY = "".join(BLOCKS["publicKey"]["hex"])
MESSAGE = bytes(range(0xa0, 0xc4))
SIGNATURE = bytes.fromhex("".join(BLOCKS["signature"]["hex"]))


class DeviceSignTest(unittest.TestCase):
    def setUp(self):
        self.master, self.slave = pty.openpty()
        self.addCleanup(os.close, self.master)
        self.addCleanup(os.close, self.slave)
        self.original = termios.tcgetattr(self.slave)
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.path = Path(directory.name) / "message"

    def run_cli(self, reply=None, *, key=KEY, message=MESSAGE, timeout="0.5", reject=False,
                stale=False, delay=0.02, destination=None, stdout=subprocess.PIPE):
        self.path.write_bytes(message)
        command = [sys.executable, "-B", str(CLI), "--tty", os.ttyname(self.slave),
                   "--message", str(self.path)]
        if timeout is not None:
            command.extend(['--timeout', timeout])
        if key is not None:
            command.extend(["--public-key", key])
        if destination is not None:
            command.extend(['--output', str(destination)])
        with subprocess.Popen(command, stdout=stdout, stderr=subprocess.PIPE) as process:
            try:
                if not reject and not stale:
                    request = bytearray()
                    while len(request) < 36:
                        self.assertTrue(select.select([self.master], [], [], 3)[0], "missing request")
                        request.extend(os.read(self.master, 4096))
                    self.assertEqual(request, message)
                    for chunk in reply or ():
                        try:
                            process.wait(timeout=delay)
                            break
                        except subprocess.TimeoutExpired:
                            self.assertEqual(os.write(self.master, chunk), len(chunk))
                output, error = process.communicate(timeout=5)
            finally:
                if process.poll() is None:
                    process.kill()
        self.assertFalse(select.select([self.master], [], [], 0)[0], "unexpected request or retry")
        self.assertEqual(self.original, termios.tcgetattr(self.slave))
        if process.returncode:
            self.assertEqual(output, b"" if stdout == subprocess.PIPE else None)
            self.assertNotIn(b"Traceback", error)
            self.assertEqual(process.returncode, 2 if reject else 1, error)
        else:
            self.assertEqual(output, SIGNATURE if destination is None else b"")
        return process.returncode, error

    def test_fragmented_signature(self):
        status, error = self.run_cli([SIGNATURE[:1], SIGNATURE[1:4000], SIGNATURE[4000:]])
        self.assertEqual(status, 0, error)

    def test_nonblocking_pipe_rejected_before_request(self):
        reader, writer = os.pipe()
        self.addCleanup(os.close, reader)
        self.addCleanup(os.close, writer)
        if hasattr(fcntl, 'F_SETPIPE_SZ'):
            fcntl.fcntl(writer, fcntl.F_SETPIPE_SZ, 4096)
        os.set_blocking(writer, False)
        status, error = self.run_cli(reject=True, stdout=writer)
        self.assertEqual(status, 2, error)
        self.assertIn(b'blocking', error)
        self.assertFalse(select.select([reader], [], [], 0)[0])

    def test_atomic_publication(self):
        destination = self.path.with_name('signature')
        status, error = self.run_cli([bytes(len(SIGNATURE))], destination=destination)
        self.assertEqual(status, 1, error)
        self.assertFalse(destination.exists())
        status, error = self.run_cli([SIGNATURE], destination=destination)
        self.assertEqual(status, 0, error)
        self.assertEqual(destination.read_bytes(), SIGNATURE)
        self.assertEqual(self.run_cli(reject=True, destination=destination)[0], 2)
        self.assertEqual(destination.read_bytes(), SIGNATURE)
        self.assertEqual(set(destination.parent.iterdir()), {self.path, destination})

    def test_invalid_arguments_never_send(self):
        for options in ({"key": None}, {"key": KEY[:-2]}, {"key": "g" * 72},
                        {"message": MESSAGE[:-1]}, {"message": MESSAGE + b"\n"},
                        {"timeout": None}, {"timeout": "nan"}, {"timeout": "inf"}, {"timeout": "0"}):
            with self.subTest(options=options):
                self.assertEqual(self.run_cli(reject=True, **options)[0], 2)

    def test_silence_and_truncation(self):
        for reply in ([], [SIGNATURE[:-1]]):
            with self.subTest(chunks=len(reply)):
                status, error = self.run_cli(reply, timeout="0.2")
                self.assertEqual(status, 1)
                self.assertIn(b"timeout", error)
                self.assertIn(b"ticket", error)

    def test_overlong_reply(self):
        for reply in ([SIGNATURE + b"!"], [SIGNATURE, b"!"]):
            with self.subTest(chunks=len(reply)):
                status, error = self.run_cli(reply)
                self.assertEqual(status, 1)
                self.assertIn(b"extra input", error)

    def test_stale_input_prevents_request(self):
        tty.setraw(self.slave)
        self.original = termios.tcgetattr(self.slave)
        os.write(self.master, b"stale\n")
        status, error = self.run_cli(stale=True)
        self.assertEqual(status, 1)
        self.assertIn(b"before request", error)

    def test_partial_reads_do_not_reset_deadline(self):
        status, error = self.run_cli([SIGNATURE[:100], SIGNATURE[100:]], timeout="0.3", delay=0.2)
        self.assertEqual(status, 1)
        self.assertIn(b"timeout after 100", error)

    def test_verifier_binds_all_inputs(self):
        changed = SIGNATURE[:-1] + bytes([SIGNATURE[-1] ^ 1])
        for reply, key, message in ((changed, KEY, MESSAGE), (SIGNATURE, "00" * 36, MESSAGE),
                                    (SIGNATURE, KEY, bytes(range(36)))):
            with self.subTest(key=key, message=message):
                status, error = self.run_cli([reply], key=key, message=message)
                self.assertEqual(status, 1)
                self.assertIn(b"verification failed", error)


if __name__ == "__main__":
    unittest.main()
