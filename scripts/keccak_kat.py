#!/usr/bin/env python3
"""Cross-check the known answers embedded in Tests/Keccak.lean against independent oracles.

Oracles: OpenSSL's `dgst -keccak-256` for Keccak-256 and Python's `hashlib.shake_256` for SHAKE256.
The vectors are parsed out of the Lean test file, so this script checks the file that the Lean build
evaluates with `#guard`, not a copy of it.

    python3 scripts/keccak_kat.py [--lean Tests/Keccak.lean] [--json OUT.json]
"""

import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path


def ramp(n):
    return bytes(i % 256 for i in range(n))


def keccak256(data):
    out = subprocess.run(
        ["openssl", "dgst", "-keccak-256"],
        input=data, stdout=subprocess.PIPE, check=True,
    ).stdout.decode()
    return bytes.fromhex(out.split("= ")[1].strip())


def shake256(data, length):
    return hashlib.shake_256(data).digest(length)


def words_le(digest):
    """A 32-byte digest as four little-endian 64-bit words, the `Digest256` layout."""
    return [int.from_bytes(digest[8 * i:8 * i + 8], "little") for i in range(4)]


def block(text, name):
    """The text of `def name ...`, up to the blank line that ends it."""
    start = text.index("def " + name)
    end = text.index("\n\n", start)
    return text[start:end]


def entries(body):
    """The `(a, b, hex "...")` entries of a vector table: the leading numbers and the joined hex.

    An entry starts at a line beginning with `  (` and runs over its `++` continuation lines.
    """
    current = []
    for line in body.splitlines():
        if line.startswith("  ("):
            if current:
                yield _entry(current)
            current = [line]
        elif current:
            current.append(line)
    if current:
        yield _entry(current)


def _entry(lines):
    head = re.match(r"\s*\(([\d, ]+)", lines[0])
    numbers = [int(x) for x in head.group(1).split(",") if x.strip()]
    payload = "".join(re.findall(r'"([0-9a-f]+)"', "\n".join(lines)))
    return numbers, bytes.fromhex(payload)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", default="Tests/Keccak.lean")
    parser.add_argument("--json", default=None)
    args = parser.parse_args()

    text = Path(args.lean).read_text()
    results = []

    def check(name, got, expected):
        ok = got == expected
        results.append({"check": name, "ok": ok,
                        "got": got.hex() if isinstance(got, bytes) else got,
                        "expected": expected.hex() if isinstance(expected, bytes) else expected})
        print(("PASS  " if ok else "FAIL  ") + name)
        return ok

    # Keccak-256 as four little-endian words (`#v[...]` guards and `abcDigest`).
    for label, data, pattern in [
        ("keccak256 [] words", b"", r"#guard keccak256 \[\] =\s*#v\[([^\]]+)\]"),
        ("keccak256 \"abc\" words", b"abc", r"def abcDigest : Digest256 :=\s*#v\[([^\]]+)\]"),
    ]:
        m = re.search(pattern, text)
        expected = [int(x.strip(), 16) for x in m.group(1).split(",")]
        check(label, words_le(keccak256(data)), expected)

    for m in re.finditer(r"#guard keccak256 \(ramp (\d+)\) =\s*#v\[([^\]]+)\]", text):
        n = int(m.group(1))
        expected = [int(x.strip(), 16) for x in m.group(2).split(",")]
        check(f"keccak256 (ramp {n}) words", words_le(keccak256(ramp(n))), expected)

    # Keccak-256 as bytes (OpenSSL's answers).
    for numbers, digest in entries(block(text, "keccakRamps")):
        n = numbers[0]
        check(f"keccak256 (ramp {n}) bytes", keccak256(ramp(n)), digest)

    # SHAKE256 read to 126 bytes.
    for name, data in [("shake126Empty", b""), ("shake126Abc", b"abc")]:
        body = block(text, name)
        expected = bytes.fromhex("".join(re.findall(r'"([0-9a-f]+)"', body)))
        check(f"shake256 {name}", shake256(data, 126), expected)

    for numbers, out in entries(block(text, "shake126Ramps")):
        n = numbers[0]
        check(f"shake256 (ramp {n}) 126", shake256(ramp(n), 126), out)

    # SHAKE256 read past the first block.
    for numbers, out in entries(block(text, "shakeLongRamps")):
        n, length = numbers[0], numbers[1]
        check(f"shake256 (ramp {n}) {length}", shake256(ramp(n), length), out)

    # Windows of the 82-byte ramp read to 648 and 18,432 bytes.
    for name, length in [("shakeWindows648", 648), ("shakeWindows18432", 18432)]:
        stream = shake256(ramp(82), length)
        for numbers, window in entries(block(text, name)):
            offset = numbers[0]
            check(f"shake256 (ramp 82) {length} at {offset}",
                  stream[offset:offset + len(window)], window)

    failures = [r for r in results if not r["ok"]]
    print(f"\n{len(results) - len(failures)}/{len(results)} checks passed")
    if args.json:
        Path(args.json).write_text(json.dumps(results, indent=2) + "\n")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
