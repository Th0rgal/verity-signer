#!/usr/bin/env python3
"""
Phase 0 Read-Only Factory State Audit for Baochip-1x / Dabao.

Uses only Python stdlib (os, termios, select, subprocess) so it runs on NixOS
without pyserial. Sends non-destructive console queries ('ver', 'help') over
USB CDC-ACM and saves a timestamped receipt before any developer-mode UF2 flash.
"""

from __future__ import annotations

import datetime as dt
import json
import os
import pathlib
import select
import subprocess
import sys
import termios
import time

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
RECEIPT_DIR = REPO_ROOT / "receipts"


def configure_serial(fd: int) -> None:
    attrs = termios.tcgetattr(fd)
    attrs[0] = 0
    attrs[1] = 0
    attrs[2] = termios.CS8 | termios.CREAD | termios.CLOCAL
    attrs[3] = 0
    attrs[4] = termios.B115200
    attrs[5] = termios.B115200
    termios.tcsetattr(fd, termios.TCSANOW, attrs)


def drain(fd: int, timeout_s: float = 0.7) -> str:
    buf = bytearray()
    deadline = time.monotonic() + timeout_s
    while time.monotonic() < deadline:
        readable, _, _ = select.select([fd], [], [], 0.08)
        if readable:
            try:
                chunk = os.read(fd, 4096)
                if not chunk:
                    break
                buf.extend(chunk)
            except BlockingIOError:
                pass
    return buf.decode("utf-8", errors="replace")


def run_cmd(cmd: list[str]) -> str:
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    return (proc.stdout + proc.stderr).strip()


def main() -> int:
    tty_path = sys.argv[1] if len(sys.argv) > 1 else "/dev/ttyACM0"
    RECEIPT_DIR.mkdir(parents=True, exist_ok=True)

    usb_info = run_cmd(["lsusb", "-d", "1d50:6196", "-v"])
    udisks_info = run_cmd(["udisksctl", "info", "-b", "/dev/disk/by-label/BAOCHIP"])

    console_log: dict[str, str] = {}
    fd = os.open(tty_path, os.O_RDWR | os.O_NOCTTY | os.O_NONBLOCK)
    try:
        configure_serial(fd)
        time.sleep(0.15)
        _ = drain(fd, 0.2)
        os.write(fd, b"\r")
        console_log["banner"] = drain(fd, 0.6)
        for cmd in ("audit", "ifr", "has-crc"):
            os.write(fd, f"{cmd}\r".encode("ascii"))
            console_log[cmd] = drain(fd, 1.5)
    finally:
        os.close(fd)

    record = {
        "captured_at_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "tty_device": tty_path,
        "usb_lsusb": usb_info,
        "udisks_baochip": udisks_info,
        "console": console_log,
    }

    json_path = RECEIPT_DIR / "factory-state.json"
    txt_path = RECEIPT_DIR / "factory-state.txt"
    json_path.write_text(json.dumps(record, indent=2) + "\n")

    lines = [
        f"Captured UTC: {record['captured_at_utc']}",
        f"TTY Device:   {tty_path}",
        "",
        "=== Console: banner ===",
        console_log.get("banner", ""),
        "=== Console: audit ===",
        console_log.get("audit", ""),
        "=== Console: ifr ===",
        console_log.get("ifr", ""),
        "=== Console: has-crc ===",
        console_log.get("has-crc", ""),
    ]
    txt_path.write_text("\n".join(lines) + "\n")
    print(txt_path.read_text())
    print(f"[factory_audit] Saved receipts to {json_path} and {txt_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
