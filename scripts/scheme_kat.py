#!/usr/bin/env python3
"""Cross-check the key and the signature of the Lean port with the pinned Python reference.

    python3 scripts/scheme_kat.py --dir DIR [--bin PATH] [--json FILE] [--log FILE]

`DIR` holds the hexadecimal files that `scheme-kat --out-dir DIR` writes: `seed.hex`, `message.hex`,
`public-key.hex` and `signature.hex`. With `--bin PATH`, the native `scheme-kat` is run first and its
output is recorded.

The reference is `refs/lean-sphincs/evm/sphincs.py`, the Python implementation of the pinned upstream
commit, which this script imports without modification. It is an independent implementation of the
scheme of `formal/Scheme/Spec.lean`, so agreement on the key and on the signature is evidence that the
Lean port computes the scheme of the pin, and not only that it agrees with its own vectors.

No claim is made here about gas or about on-chain verification.
"""

import argparse
import hashlib
import importlib.util
import json
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
REFS = ROOT / "refs" / "lean-sphincs"
SEED_LENGTH = 32
MESSAGE_LENGTH = 36
PUBLIC_KEY_LENGTH = 36
SIGNATURE_LENGTH = 5646
TIMING = re.compile(r"host keygen (\d+) ms, host sign (\d+) ms")


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class Log:
    """Everything the script prints, kept for the receipt."""

    def __init__(self):
        self.lines = []

    def write(self, text=""):
        print(text, flush=True)
        self.lines.append(text)


def read_hex(path):
    text = Path(path).read_text().strip()
    if not re.fullmatch(r"[0-9a-f]*", text) or len(text) % 2:
        raise ValueError(f"{path} is not a lowercase hexadecimal string")
    return bytes.fromhex(text)


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--dir", required=True, help="directory of the hexadecimal artifacts")
    parser.add_argument("--bin", help="native scheme-kat to run before the cross-check")
    parser.add_argument("--json", help="write the result as JSON to this file")
    parser.add_argument("--log", help="write the raw output to this file")
    args = parser.parse_args()

    log = Log()
    checks = []
    record = {}

    def check(name, ok):
        checks.append((name, bool(ok)))
        log.write(f"{'PASS' if ok else 'FAIL'} {name}")
        return bool(ok)

    sums = dict(reversed(line.split("  ", 1)) for line in
                (REFS / "SHA256SUMS").read_text().splitlines() if line)
    pin = (REFS / "PIN").read_text().strip()
    record["pin"] = pin
    record["sha256"] = {name: sha256(REFS / name) for name in sums}
    check("vendored-source",
          all(record["sha256"][name] == digest for name, digest in sums.items()))

    directory = Path(args.dir)
    directory.mkdir(parents=True, exist_ok=True)
    if args.bin:
        started = time.monotonic()
        run = subprocess.run([args.bin, "--out-dir", str(directory)], stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, text=True)
        record["native"] = {
            "binary": args.bin,
            "exit": run.returncode,
            "seconds": round(time.monotonic() - started, 3),
            "stdout": run.stdout,
        }
        log.write(run.stdout.rstrip("\n"))
        timing = TIMING.search(run.stdout)
        if timing:
            record["host_keygen_ms"] = int(timing.group(1))
            record["host_sign_ms"] = int(timing.group(2))
        check("native-run", run.returncode == 0)

    try:
        seed = read_hex(directory / "seed.hex")
        message = read_hex(directory / "message.hex")
        public_key = read_hex(directory / "public-key.hex")
        signature = read_hex(directory / "signature.hex")
    except (OSError, ValueError) as error:
        log.write(f"refusing: {error}")
        return 1
    record["artifacts"] = {
        "seed": seed.hex(),
        "message": message.hex(),
        "public_key": public_key.hex(),
        "signature_sha256": hashlib.sha256(signature).hexdigest(),
    }

    check("artifact-lengths",
          len(seed) == SEED_LENGTH and len(message) == MESSAGE_LENGTH
          and len(public_key) == PUBLIC_KEY_LENGTH and len(signature) == SIGNATURE_LENGTH)

    # The vectors of the pinned test file, parsed by the generator that emits them.
    generator = load("gen_scheme_kat", ROOT / "scripts" / "gen_scheme_kat.py")
    blocks = generator.collect((REFS / "formal" / "Tests" / "Spec.lean").read_text())
    vectors = {name: bytes.fromhex("".join(blocks[name]["hex"])) for name in generator.VECTORS}
    vectors["surrogates"] = [bytes.fromhex(piece) for piece in blocks["surrogates"]["hex"]]
    check("pinned-vectors", not generator.check(vectors))
    check("matches-pinned-public-key", public_key == vectors["publicKey"])
    check("matches-pinned-signature", signature == vectors["signature"])

    sphincs = load("sphincs", REFS / "evm" / "sphincs.py")
    started = time.monotonic()
    python_public_key, python_secret_key = sphincs.keygen(seed, sphincs.STANDARD)
    record["python_keygen_seconds"] = round(time.monotonic() - started, 3)
    started = time.monotonic()
    python_signature = sphincs.sign(python_secret_key, message)
    record["python_sign_seconds"] = round(time.monotonic() - started, 3)
    S, P, prf, root, b, kept, surrogates = python_secret_key
    record["python_public_key"] = python_public_key.hex()

    check("python-keygen", python_public_key == public_key)
    check("python-key-parts",
          P == vectors["P"] and prf == vectors["prf"] and root == vectors["root"]
          and b == sphincs.STANDARD and surrogates == vectors["surrogates"]
          and kept[sphincs.STANDARD][0] == vectors["keptRoot"])
    check("python-sign", python_signature == signature)
    check("python-verify", sphincs.verify(public_key, message, signature))

    # Negative controls: the verifier of the reference rejects what the pinned file expects it to.
    check("python-reject-reversed-message", not sphincs.verify(public_key, message[::-1], signature))
    check("python-reject-last-bit-flip",
          not sphincs.verify(public_key, message, signature[:-1] + bytes([signature[-1] ^ 1])))
    check("python-reject-short-signature", not sphincs.verify(public_key, message, signature[:-1]))
    check("python-reject-long-signature",
          not sphincs.verify(public_key, message, signature + b"\x00"))
    check("python-reject-long-public-key",
          not sphincs.verify(public_key + b"\x00", message, signature))
    # The one-time signature of layer 1 of `highSignature`, replaced by the one made at digit sum 341.
    high, wots = vectors["highSignature"], vectors["sum341Wots"]
    layer1 = (sphincs.N + sphincs.K * (sphincs.A + 1) * sphincs.N
              + 4 + sphincs.V * sphincs.N + sphincs.LAYERS[0] * sphincs.N)
    check("python-reject-pinned-sum341",
          not sphincs.verify(vectors["highPublicKey"], message,
                             high[:layer1] + wots + high[layer1 + len(wots):]))

    failed = [name for name, ok in checks if not ok]
    log.write(f"{len(checks)} checks, {len(failed)} failed")
    record["checks"] = [{"name": name, "ok": ok} for name, ok in checks]
    record["failed"] = failed
    record["python"] = sys.version.split()[0]

    if args.json:
        Path(args.json).parent.mkdir(parents=True, exist_ok=True)
        Path(args.json).write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
    if args.log:
        Path(args.log).parent.mkdir(parents=True, exist_ok=True)
        Path(args.log).write_text("\n".join(log.lines) + "\n")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
