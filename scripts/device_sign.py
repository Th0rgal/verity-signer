#!/usr/bin/env python3
"""Send one raw LeanKey message and write the verified binary signature to stdout.

Compare the exact message on the trusted display before confirming. Silence does
not mean the signing ticket was unused. Never automatically repeat a request.
"""

import argparse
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


def exchange(path, message, timeout):
    fd = os.open(path, os.O_RDWR | os.O_NOCTTY | os.O_NONBLOCK)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        original = termios.tcgetattr(fd)
        raw = termios.tcgetattr(fd)
        raw[:6] = [0, 0, termios.CS8 | termios.CREAD | termios.CLOCAL, 0,
                   termios.B115200, termios.B115200]
        raw[6][termios.VMIN] = 1
        raw[6][termios.VTIME] = 0
        termios.tcsetattr(fd, termios.TCSANOW, raw)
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
    parser.add_argument("--public-key", required=True, help="72 hex digits from a trusted source")
    parser.add_argument("--message", required=True, type=Path, help="file containing 36 raw bytes")
    parser.add_argument("--output", type=Path, help="atomically publish a new signature file instead of stdout")
    parser.add_argument("--timeout", type=float, default=60, help="reply deadline in seconds (default 60)")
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
        print(f"Confirm only these bytes on the device: {message.hex()}", file=sys.stderr, flush=True)
        signature = exchange(args.tty, message, args.timeout)
        if not verify(public_key, message, signature):
            raise ValueError("signature verification failed")
        publish(signature, args.output)
    except (OSError, ValueError, termios.error, KeyboardInterrupt) as error:
        reason = str(error) or "interrupted"
        parser.exit(1, f"{reason}; a ticket may have been used. Do not retry automatically.\n")


if __name__ == "__main__":
    main()
