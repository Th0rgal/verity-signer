#!/usr/bin/env python3
"""
Flash a signed Baochip-1x `.uf2` over `boot1` USB CDC-ACM (`uf2 <base64>`),
verify signature acceptance via `audit`, and optionally execute `boot`.
"""

from __future__ import annotations

import argparse
import base64
import os
import pathlib
import select
import struct
import termios
import time


def open_serial(tty_path: str) -> int:
    fd = os.open(tty_path, os.O_RDWR | os.O_NOCTTY | os.O_NONBLOCK)
    attrs = termios.tcgetattr(fd)
    attrs[0] = 0
    attrs[1] = 0
    attrs[2] = termios.CS8 | termios.CREAD | termios.CLOCAL
    attrs[3] = 0
    attrs[4] = termios.B115200
    attrs[5] = termios.B115200
    termios.tcsetattr(fd, termios.TCSANOW, attrs)
    return fd


def drain(fd: int, timeout_s: float = 0.4, stop_substr: str | None = None) -> str:
    buf = bytearray()
    deadline = time.monotonic() + timeout_s
    while time.monotonic() < deadline:
        readable, _, _ = select.select([fd], [], [], 0.03)
        if readable:
            try:
                chunk = os.read(fd, 4096)
                if chunk:
                    buf.extend(chunk)
                    if stop_substr and stop_substr.encode() in buf:
                        break
            except BlockingIOError:
                pass
    return buf.decode("utf-8", errors="replace")


def main() -> int:
    ap = argparse.ArgumentParser(description="Flash UF2 to Dabao boot1 over USB CDC-ACM")
    ap.add_argument("uf2_file", type=pathlib.Path)
    ap.add_argument("--tty", default="/dev/ttyACM0")
    ap.add_argument("--boot", action="store_true", help="Send 'boot' after verifying audit")
    args = ap.parse_args()

    uf2 = args.uf2_file.read_bytes()
    assert len(uf2) % 512 == 0, f"Invalid UF2 size: {len(uf2)}"
    nblocks = len(uf2) // 512

    fd = open_serial(args.tty)
    try:
        _ = drain(fd, 0.15)
        # Disable local echo during fast block upload so lines stay compact
        os.write(fd, b"localecho off\r")
        _ = drain(fd, 0.2)

        for idx in range(nblocks):
            block = uf2[idx * 512 : (idx + 1) * 512]
            target_addr = struct.unpack("<I", block[12:16])[0]
            b64 = base64.b64encode(block).decode("ascii")
            cmd = f"uf2 {b64}\r".encode("ascii")
            # Write in small chunks so CDC-ACM RX ring never overflows
            off = 0
            while off < len(cmd):
                n = os.write(fd, cmd[off : off + 128])
                off += n
                time.sleep(0.002)
            resp = drain(fd, 1.0, stop_substr="Wrote ")
            expected = f"0x{target_addr:x}"
            if "Wrote " not in resp or expected not in resp:
                raise RuntimeError(f"Block {idx}/{nblocks} (@ {expected}) failed: {resp!r}")

        print(f"[uf2_flash] Flashed {nblocks} UF2 blocks ({nblocks * 256} B) to RRAM.")

        os.write(fd, b"audit\r")
        audit_out = drain(fd, 1.5, stop_substr="Boot1 anti-rollback")
        print("=== Post-Flash boot1 audit ===")
        print(audit_out.strip())

        if args.boot:
            print("=== Booting baremetal image ===")
            t0 = time.monotonic()
            os.write(fd, b"boot\r")
            boot_out = drain(fd, 0.8)
            if boot_out.strip():
                print(boot_out.strip())
    finally:
        try:
            os.close(fd)
        except OSError:
            pass

    if args.boot:
        # Wait for board reset / USB re-enumeration
        deadline = time.monotonic() + 8.0
        time.sleep(0.6)
        while time.monotonic() < deadline:
            if os.path.exists(args.tty):
                try:
                    fd2 = open_serial(args.tty)
                    os.close(fd2)
                    dt_s = time.monotonic() - t0
                    print(f"[uf2_flash] Device re-enumerated on {args.tty} after {dt_s:.3f}s")
                    return 0
                except OSError:
                    pass
            time.sleep(0.05)
        print(f"[uf2_flash] Warning: {args.tty} did not re-appear within 8s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
