"""Exercise the CLI against a pseudo-terminal, never a hardware port."""

from concurrent.futures import ThreadPoolExecutor
import errno
import os
import fcntl
import io
from pathlib import Path
import pty
import select
import socket
import subprocess
import sys
import tempfile
import termios
import tty
import unittest
from unittest import mock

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


class PC13Test(unittest.TestCase):
    def setUp(self):
        # The CLI normally imports sibling scripts via its script directory.
        with mock.patch.object(sys, "path", [str(CLI.parent), *sys.path]):
            import device_sign
        self.host = device_sign

    def session(self, marker=b"Y", trailer=b"", reconnect_error=False):
        first, stage = socket.socketpair()
        second, signer = socket.socketpair()
        for sock in (first, stage, second, signer):
            self.addCleanup(sock.close)
            sock.settimeout(2)
        tty = Path("/dev/ttyACM1")
        old = (Path("/sys/devices/usb1/1-2"), 5)
        with mock.patch.object(Path, "resolve", return_value=tty), \
             mock.patch.object(self.host, "wallet_identity", return_value=old), \
             mock.patch.object(self.host, "connect_wallet", return_value=first.detach()), \
             mock.patch.object(self.host, "reconnect_wallet") as reconnect, \
             mock.patch.object(sys, "stderr", new_callable=io.StringIO) as prompts, \
             ThreadPoolExecutor(max_workers=1) as pool:
            def handoff(*args):
                self.assertFalse(select.select([stage], [], [], 0)[0], "DTR dropped before reconnect")
                if reconnect_error:
                    raise TimeoutError("no new wallet")
                return second.detach()

            reconnect.side_effect = handoff
            result = pool.submit(self.host.exchange_pc13, str(tty), MESSAGE, 2)
            self.assertEqual(stage.recv(100), b"D" + MESSAGE)
            stage.sendall(marker)
            if marker != b"Y":
                with self.assertRaisesRegex(ValueError, "staged"):
                    result.result()
                self.assertEqual(prompts.getvalue(), "")
                reconnect.assert_not_called()
                return
            if reconnect_error:
                with self.assertRaisesRegex(TimeoutError, "no new wallet"):
                    result.result()
                self.assertEqual(stage.recv(100), b"")
                self.assertFalse(select.select([signer], [], [], 0)[0])
                return
            self.assertEqual(signer.recv(100), b"G")
            self.assertEqual(stage.recv(100), b"")
            signer.sendall(SIGNATURE[:32])
            signer.sendall(SIGNATURE[32:] + trailer)
            self.assertEqual(signer.recv(100), b"X")
            if trailer:
                with self.assertRaisesRegex(ValueError, "extra"):
                    result.result()
            else:
                self.assertEqual(result.result(), SIGNATURE)
            if not trailer:
                self.assertEqual(signer.recv(100), b"")
            self.assertIn("Press and release SW2", prompts.getvalue())
            self.assertEqual(stage.recv(100), b"")
            reconnect.assert_called_once()
            self.assertEqual(reconnect.call_args.args[0], old)

    def test_staged_signature_and_close(self):
        self.session()

    def test_refused_stage(self):
        self.session(marker=b"N")

    def test_extra_signature_byte_still_closes(self):
        self.session(trailer=b"!")

    def test_reconnect_failure_releases_staging_fd(self):
        self.session(reconnect_error=True)

    def test_other_message_rejected_before_usb_access(self):
        with mock.patch.object(Path, "resolve") as resolve:
            with self.assertRaisesRegex(ValueError, "fixed public demo"):
                self.host.exchange_pc13("/dev/ttyACM0", bytes(36), 1)
            resolve.assert_not_called()

    def test_sysfs_races_during_discovery_and_open(self):
        tty = Path("/sys/class/tty/ttyACM2")
        previous = (Path("/usb/1-2"), 10)
        current = (previous[0], 11)
        errors = [OSError(errno.ENODEV, "disappeared"), OSError(errno.ENXIO, "gone")]
        with mock.patch.object(self.host, "SYS_TTYS") as root, \
             mock.patch.object(self.host, "wallet_identity", side_effect=[*errors, current, current, current]), \
             mock.patch.object(self.host, "connect_wallet", side_effect=[*errors, 42]) as connect, \
             mock.patch.object(self.host.time, "sleep"):
            root.glob.return_value = [tty]
            self.assertEqual(self.host.reconnect_wallet(previous, self.host.time.monotonic() + 1), 42)
            self.assertEqual(connect.call_args_list, [mock.call(tty, current)] * 3)

    def test_signature_read_uses_remaining_session_time(self):
        with mock.patch.object(self.host.time, "monotonic", side_effect=[9, 10]), \
             mock.patch.object(select, "select", return_value=([7], [], [])) as poll, \
             mock.patch.object(os, "read", return_value=b"a"):
            with self.assertRaises(TimeoutError):
                self.host.pc13_read(7, len(SIGNATURE), 10)
            poll.assert_called_once_with([7], [], [], 1)

    def test_recovery_on_staged_port_aborts_without_opening(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            usb = root / '3-1'
            interface = usb / 'interface'
            interface.mkdir(parents=True)
            tty = root / 'ttyACM1'
            tty.mkdir()
            (tty / 'device').symlink_to(interface)
            for name, value in zip(('idVendor', 'idProduct', 'serial', 'product', 'devnum'),
                                   ('1d50', '6196', 'KAX62A', 'Baochip-1x', '37')):
                (usb / name).write_text(value)
            with mock.patch.object(self.host, 'SYS_TTYS', root), \
                 mock.patch.object(self.host, 'connect_wallet') as connect:
                for previous in ((root / '3-2', 35), (usb, 37)):
                    with self.assertRaises(ValueError):
                        self.host.wallet_identity(tty, previous)
                with self.assertRaisesRegex(OSError, 'returned to boot1'):
                    self.host.reconnect_wallet((usb, 35), self.host.time.monotonic() + 1)
                connect.assert_not_called()

    def test_reconnect_filters_identity_and_waits_for_acl(self):
        elapsed = [0.0]

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            boards = [("1-2", 10, "KAX62A"), ("1-3", 11, "KAX62A"), ("1-4", 11, "other")]
            for index, (port, number, serial) in enumerate(boards):
                usb = root / port
                interface = usb / "interface"
                interface.mkdir(parents=True)
                for field, value in zip(("idVendor", "idProduct", "serial", "product", "devnum"),
                                        ("1d50", "6196", serial, "LeanKey PQ Wallet", str(number))):
                    (usb / field).write_text(value)
                tty = root / f"ttyACM{index}"
                tty.mkdir()
                (tty / "device").symlink_to(interface)
            previous = (root / "1-2", 10)
            current = (previous[0], 11)
            def open_after_acl(tty, identity):
                self.assertEqual((tty, identity), (root / "ttyACM0", current))
                if elapsed[0] < 10:
                    raise PermissionError(errno.EACCES, "ACL pending")
                return 42

            def tick(seconds):
                elapsed[0] += seconds
                if elapsed[0] >= 1:
                    (previous[0] / "devnum").write_text("11")

            with mock.patch.object(self.host, "SYS_TTYS", root), \
                 mock.patch.object(self.host.time, "monotonic", side_effect=lambda: elapsed[0]), \
                 mock.patch.object(self.host.time, "sleep", side_effect=tick), \
                 mock.patch.object(self.host, "connect_wallet", side_effect=open_after_acl):
                with self.assertRaises(TimeoutError):
                    self.host.reconnect_wallet(previous, 0.5)
                self.assertEqual(self.host.reconnect_wallet(previous, 12), 42)


if __name__ == "__main__":
    unittest.main()
