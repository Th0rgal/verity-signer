"""Explicit public-vector provisioning, or read-only validation of the staged app's retained key."""

import argparse
import os
from pathlib import Path
import time

from run_chain_probe import stage_boot, wait_for
from run_sign_probe import receive
from stage_application import records
from stage_probe import DEVELOPER, check, drain

LIVE = Path(__file__).resolve().parents[1] / 'plugins/bao1x/build/live/live.bin'
PUBLIC = bytes.fromhex('44912ee3d24337b15f6a4a72f5a7660a52498f47d487be44cb276ae40de787f98b48a2d3')


def recovery(app):
    _, fd = wait_for(app, 'Baochip-1x', 120)
    try:
        drain(fd, 0.3)
        if check(fd) != DEVELOPER:
            raise RuntimeError('post-reset validation failed')
    finally:
        os.close(fd)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stage-sha256')
    parser.add_argument('--live-fast', action='store_true')
    parser.add_argument('--initialize-public-vector', action='store_true')
    args = parser.parse_args()
    if args.initialize_public_vector and not args.stage_sha256:
        parser.error('initialization requires explicitly staging the reviewed image')
    image = Path(__file__).resolve().parents[1] / 'plugins/bao1x/build' / ('live-fast' if args.live_fast else 'live') / 'live.bin'
    app, fd = stage_boot(records(image, args.stage_sha256) if args.stage_sha256 else None)
    try:
        command = b'P' if args.initialize_public_vector else b'V'
        if os.write(fd, command) != 1 or receive(fd, 1, 5) != b'A':
            raise RuntimeError('missing start marker')
        start = time.monotonic()
        print(command.decode(), 'started', flush=True)
        result = receive(fd, 1, 600)
        print(f'{result.hex()} after {time.monotonic()-start:.6f}s', flush=True)
        if result != b'V' or receive(fd, 36, 5) != PUBLIC:
            raise RuntimeError('retained key or journal check failed; no automatic retry')
        print('PASS pinned public key, digest and journal agreement', PUBLIC.hex(), flush=True)
    finally:
        os.close(fd)
    recovery(app)


if __name__ == '__main__':
    main()
