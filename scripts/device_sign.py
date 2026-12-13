#!/usr/bin/env python3
"""Send one raw LeanKey message and write the verified binary signature to stdout.

In legacy mode, compare the exact message on the trusted display before confirming.
PC13 runs the fixed public demo (a0 through c3) on a board without a display. Silence does
not mean the signing ticket was unused. Never automatically repeat a request.
"""

import argparse
import errno
import fcntl
import os
from pathlib import Path
import re
import select
import sys
import tempfile
import termios
import time

from scheme_kat import MESSAGE_LENGTH, PUBLIC_KEY_LENGTH, REFS, SIGNATURE_LENGTH, load, sha256


def verifier():
    source = REFS / "evm/sphincs.py"
    entry = f"{sha256(source)}  evm/sphincs.py"
    if entry not in (REFS / "SHA256SUMS").read_text().splitlines():
        raise ValueError("pinned verifier checksum mismatch")
    return load("sphincs", source).verify


def configure_serial(fd):
    raw = termios.tcgetattr(fd)
    raw[:6] = [0, 0, termios.CS8 | termios.CREAD | termios.CLOCAL, 0,
               termios.B115200, termios.B115200]
    raw[6][termios.VMIN] = 1
    raw[6][termios.VTIME] = 0
    termios.tcsetattr(fd, termios.TCSANOW, raw)


def exchange(path, message, timeout):
    fd = os.open(path, os.O_RDWR | os.O_NOCTTY | os.O_NONBLOCK)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        original = termios.tcgetattr(fd)
        configure_serial(fd)
        try:
            if select.select([fd], [], [], 0)[0]:
                raise ValueError("unexpected input before request")
            deadline = time.monotonic() + timeout
            if os.write(fd, message) != MESSAGE_LENGTH:
                raise OSError("short request write")
            reply = bytearray()
            while len(reply) < SIGNATURE_LENGTH:
                remaining = deadline - time.monotonic()
                if remaining <= 0 or not select.select([fd], [], [], remaining)[0]:
                    raise TimeoutError(f"timeout after {len(reply)} reply bytes")
                chunk = os.read(fd, SIGNATURE_LENGTH + 1 - len(reply))
                if not chunk:
                    raise OSError("disconnected during reply")
                reply.extend(chunk)
            if len(reply) != SIGNATURE_LENGTH or select.select([fd], [], [], 0.1)[0]:
                raise ValueError("extra input or disconnect after signature")
            return bytes(reply)
        finally:
            termios.tcsetattr(fd, termios.TCSANOW, original)
    finally:
        os.close(fd)


SYS_TTYS = Path("/sys/class/tty")
PC13_MESSAGE = bytes(range(0xa0, 0xc4))
WALLET = ("1d50", "6196", "KAX62A", "LeanKey PQ Wallet")


def wallet_identity(tty, previous=None):
    usb = (tty / "device").resolve(strict=True).parent
    fields = ("idVendor", "idProduct", "serial", "product")
    identity = tuple((usb / field).read_text().strip() for field in fields)
    number = int((usb / "devnum").read_text())
    if (previous and usb == previous[0] and number != previous[1] and
            identity == (*WALLET[:3], "Baochip-1x")):
        raise OSError("KAX62A returned to boot1 before signature retrieval")
    if identity != WALLET:
        raise ValueError("unexpected USB wallet identity")
    return usb, number


def connect_wallet(tty, expected):
    path = Path("/dev") / tty.name
    fd = os.open(path, os.O_RDWR | os.O_NOCTTY | os.O_NONBLOCK)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        fcntl.ioctl(fd, termios.TIOCEXCL)
        if wallet_identity(tty) != expected or os.fstat(fd).st_rdev != path.stat().st_rdev:
            raise OSError(errno.ENODEV, "CDC node changed during open")
        configure_serial(fd)
        return fd
    except BaseException:
        os.close(fd)
        raise


def remaining(deadline):
    seconds = deadline - time.monotonic()
    if seconds <= 0:
        raise TimeoutError("PC13 session deadline expired")
    return seconds


def reconnect_wallet(previous, deadline):
    announced = None
    while True:
        remaining(deadline)
        for tty in SYS_TTYS.glob("ttyACM*"):
            try:
                current = wallet_identity(tty, previous)
                if current[0] == previous[0] and current[1] != previous[1]:
                    if announced != current:
                        print(f"KAX62A reconnected on {tty.name}, USB device {current[1]}",
                              file=sys.stderr, flush=True)
                        announced = current
                    return connect_wallet(tty, current)
            except ValueError:
                continue
            except (OSError, termios.error) as error:
                if not error.args or error.args[0] not in (errno.ENOENT, errno.EACCES, errno.EPERM, errno.ENODEV, errno.ENXIO):
                    raise
        time.sleep(min(0.05, remaining(deadline)))


def pc13_send(fd, command, deadline):
    if select.select([fd], [], [], 0)[0]:
        raise ValueError("unexpected input before request")
    remaining(deadline)
    if os.write(fd, command) != len(command):
        raise OSError("short PC13 command write")


def pc13_read(fd, size, deadline):
    reply = bytearray()
    while len(reply) < size:
        if not select.select([fd], [], [], remaining(deadline))[0]:
            raise TimeoutError(f"timeout after {len(reply)} reply bytes")
        chunk = os.read(fd, size - len(reply))
        if not chunk:
            raise OSError("disconnected during PC13 reply")
        reply.extend(chunk)
    return bytes(reply)


def exchange_pc13(path, message, timeout):
    if message != PC13_MESSAGE:
        raise ValueError("PC13 requires the fixed public demo message a0 through c3")
    deadline = time.monotonic() + timeout
    node = Path(path).resolve(strict=True)
    if node.parent != Path("/dev") or not re.fullmatch(r"ttyACM[0-9]+", node.name):
        raise ValueError("expected a CDC ttyACM device")
    tty = SYS_TTYS / node.name
    previous = wallet_identity(tty)
    stage_fd = connect_wallet(tty, previous)
    try:
        pc13_send(stage_fd, b"D" + message, deadline)
        if pc13_read(stage_fd, 1, deadline) != b"Y":
            raise ValueError("missing staged acknowledgement")
        print("Fixed public demo (a0 through c3). Press and release SW2 on the device.",
              file=sys.stderr, flush=True)
        # Dropping DTR before the new USB instance opens cancels the staged request.
        fd = reconnect_wallet(previous, deadline)
    finally:
        os.close(stage_fd)

    try:
        pc13_send(fd, b"G", deadline)
        signature = pc13_read(fd, SIGNATURE_LENGTH, deadline)
        try:
            if select.select([fd], [], [], min(0.1, remaining(deadline)))[0]:
                raise ValueError("extra input or disconnect after signature")
        finally:
            if os.write(fd, b"X") != 1:
                raise OSError("short session close write")
        return signature
    finally:
        os.close(fd)


def publish(signature, output):
    if output is None:
        remaining = memoryview(signature)
        while remaining:
            count = os.write(sys.stdout.fileno(), remaining)
            if not count:
                raise OSError('no progress writing verified signature')
            remaining = remaining[count:]
        return
    with tempfile.NamedTemporaryFile(dir=output.parent) as staged:
        if staged.write(signature) != len(signature):
            raise OSError('short signature file write')
        staged.flush()
        os.fsync(staged.fileno())
        os.link(staged.name, output)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--tty", required=True, help="dedicated idle serial port")
    parser.add_argument("--pc13", action="store_true", help="use two-phase SW2 confirmation on KAX62A")
    parser.add_argument("--public-key", required=True, help="72 hex digits from a trusted source")
    parser.add_argument("--message", required=True, type=Path, help="file containing 36 raw bytes")
    parser.add_argument("--output", type=Path, help="atomically publish a new signature file instead of stdout")
    parser.add_argument("--timeout", type=float, required=True, help="explicit reply deadline in seconds")
    args = parser.parse_args()
    if not 0 < args.timeout <= 3600:
        parser.error("timeout must be positive and at most 3600 seconds")
    if len(args.public_key) != 2 * PUBLIC_KEY_LENGTH or not re.fullmatch(r"[0-9a-fA-F]+", args.public_key):
        parser.error("expected a 36-byte hexadecimal public key")
    public_key = bytes.fromhex(args.public_key)
    if args.output is None:
        if sys.stdout.isatty() or not os.get_blocking(sys.stdout.fileno()):
            parser.error("use --output or redirect binary stdout to a blocking file or pipe")
    elif os.path.lexists(args.output) or not args.output.parent.is_dir():
        parser.error("--output requires a new file in an existing directory")
    try:
        with args.message.open("rb") as source:
            message = source.read(MESSAGE_LENGTH + 1)
        if len(message) != MESSAGE_LENGTH:
            parser.error("expected exactly 36 raw message bytes")
        verify = verifier()
        if not args.pc13:
            print(f"Confirm only these bytes on the device: {message.hex()}", file=sys.stderr, flush=True)
        transport = exchange_pc13 if args.pc13 else exchange
        signature = transport(args.tty, message, args.timeout)
        if not verify(public_key, message, signature):
            raise ValueError("signature verification failed")
        publish(signature, args.output)
    except (OSError, ValueError, termios.error, KeyboardInterrupt) as error:
        reason = str(error) or "interrupted"
        parser.exit(1, f"{reason}; a ticket may have been used. Do not retry automatically.\n")


if __name__ == "__main__":
    main()
