#!/usr/bin/env python3
"""Vendor the pinned files of ethereum/lean-sphincs into refs/lean-sphincs.

    python3 scripts/pin_upstream.py --checkout <git checkout> --pin <commit sha>

The checkout must be at the pin. The files are copied verbatim and refs/lean-sphincs/SHA256SUMS
records their hashes. Nothing in refs/ is part of the Lean build.
"""

import argparse
import hashlib
import shutil
import subprocess
import sys
from pathlib import Path

FILES = [
    "formal/Scheme/Spec.lean",
    "formal/Tests/Spec.lean",
    "formal/Tests/Vectors.lean",
    "evm/sphincs.py",
    "LICENSE-MIT",
    "LICENSE-APACHE",
]

README = """# refs/lean-sphincs

Verbatim copies of the files of `ethereum/lean-sphincs` at `{pin}`, vendored so that the known-answer
tests and the Python cross-check of this repository are reproducible without network access.

* Upstream: https://github.com/ethereum/lean-sphincs
* Pin: `{pin}`
* License: MIT or Apache-2.0, both texts are copied here
* Hashes: [`SHA256SUMS`](SHA256SUMS)

Nothing here is part of the Lean build. `scripts/gen_scheme_kat.py` reads `formal/Tests/Spec.lean` to
generate `Tests/SchemeVectors.lean`, and `scripts/scheme_kat.py` imports `evm/sphincs.py` as an
independent implementation of the same scheme. `scripts/pin_upstream.py` rewrites this directory from
a checkout at the pin.
"""


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--checkout", required=True, help="git checkout of ethereum/lean-sphincs")
    parser.add_argument("--pin", required=True, help="commit sha the checkout must be at")
    parser.add_argument("--dest", default="refs/lean-sphincs", help="destination directory")
    args = parser.parse_args()

    checkout = Path(args.checkout)
    head = subprocess.run(
        ["git", "-C", str(checkout), "rev-parse", "HEAD"],
        stdout=subprocess.PIPE, check=True, text=True,
    ).stdout.strip()
    if head != args.pin:
        print(f"refusing: checkout is at {head}, not at the pin {args.pin}", file=sys.stderr)
        return 1

    dest = Path(args.dest)
    sums = []
    for name in FILES:
        source = checkout / name
        if not source.is_file():
            print(f"missing in checkout: {name}", file=sys.stderr)
            return 1
        target = dest / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)
        sums.append(f"{sha256(target)}  {name}")

    (dest / "SHA256SUMS").write_text("\n".join(sums) + "\n")
    (dest / "PIN").write_text(args.pin + "\n")
    (dest / "README.md").write_text(README.format(pin=args.pin))
    print(f"pinned {len(FILES)} files at {args.pin} into {dest}")
    for line in sums:
        print(" ", line)
    return 0


if __name__ == "__main__":
    sys.exit(main())
