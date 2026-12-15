"""Measure the fixed public signF benchmark, not the wallet authorization path."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import select
import time

from device_sign import verifier
from run_chain_probe import stage_boot, wait_for
from stage_application import records
from stage_probe import DEVELOPER, check, drain


def receive(fd, count, timeout):
    deadline = time.monotonic() + timeout
    result = bytearray()
    while len(result) < count:
        remaining = deadline - time.monotonic()
        if remaining <= 0 or not select.select([fd], [], [], remaining)[0]:
            raise TimeoutError(f'timeout after {len(result)} of {count} bytes')
        chunk = os.read(fd, count - len(result))
        if not chunk:
            raise OSError(f'disconnect after {len(result)} of {count} bytes')
        result.extend(chunk)
    return bytes(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stage-sha256', required=True)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--sce', action='store_true')
    mode.add_argument('--sce-fast', action='store_true')
    args = parser.parse_args()
    subdir = 'sce-fast-probe' if args.sce_fast else ('sce-probe' if args.sce else 'sign-probe')
    directory = Path(__file__).resolve().parents[1] / 'plugins/bao1x/build' / subdir
    tree = (directory / 'tree.bin').read_bytes()
    if len(tree) != 37090 or tree[:32] != bytes(range(32)) or tree not in (directory / 'sign.bin').read_bytes():
        raise ValueError('wrong public benchmark tree')
    public = tree[32:50] + tree[82:100]
    verify = verifier()
    app, fd = stage_boot(records(directory / 'sign.bin', args.stage_sha256))
    try:
        if os.write(fd, b'S') != 1 or receive(fd, 1, 5) != b'A':
            raise RuntimeError('missing start marker')
        start = time.monotonic()
        print('signF started', flush=True)
        if receive(fd, 1, 1800) != b'B':
            raise RuntimeError('missing finish marker')
        print(f'signF marker interval {time.monotonic()-start:.6f}s', flush=True)
        signature = receive(fd, 5646, 10)
    finally:
        os.close(fd)
    message = bytes(range(160, 196))
    if not verify(public, message, signature) or verify(public, bytes(36), signature):
        raise RuntimeError('oracle verification failed')
    print('PASS evm/sphincs.py', public.hex(), len(signature), sha256(signature).hexdigest(), flush=True)
    (directory / 'physical.sig').write_bytes(signature)
    _, fd = wait_for(app, 'Baochip-1x')
    try:
        drain(fd, 0.3)
        if check(fd) != DEVELOPER:
            raise RuntimeError('post-reset validation failed')
    finally:
        os.close(fd)


if __name__ == '__main__':
    main()
