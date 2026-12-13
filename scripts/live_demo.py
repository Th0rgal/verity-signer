"""Boot the previously installed KAX62A demo and verify one SW2-authorized signature."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import termios
import time

from device_sign import PC13_MESSAGE, exchange_pc13, publish, verifier
from provision_demo import PUBLIC
from run_chain_probe import stage_boot

EXPECTED = 'c4695ca32e892dea01f77d1535bed0482204c3f65590545935a49e7d98fbca85'


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--timeout', type=float, default=300)
    args = parser.parse_args()
    if not 0 < args.timeout <= 3600 or os.path.lexists(args.output) or not args.output.parent.is_dir():
        parser.error('specify a new output file and a timeout in (0, 3600]')
    try:
        sign(args)
    except (OSError, RuntimeError, ValueError, termios.error, KeyboardInterrupt) as error:
        reason = str(error) or 'interrupted'
        parser.exit(1, f'{reason}; a ticket may have been used. Do not retry automatically.\n')


def sign(args):
    verify = verifier()
    print('Public demo only. Fixed message:', PC13_MESSAGE.hex(), flush=True)
    _, tty = stage_boot(None, path_only=True)
    start = time.monotonic()
    signature = exchange_pc13(tty, PC13_MESSAGE, args.timeout)
    elapsed = time.monotonic() - start
    if not verify(PUBLIC, PC13_MESSAGE, signature) or verify(PUBLIC, bytes(36), signature):
        raise ValueError('independent verification failed')
    if sha256(signature).hexdigest() != EXPECTED:
        raise ValueError('signature differs from the upstream public vector')
    publish(signature, args.output)
    print(f'PASS evm/sphincs.py: {len(signature)} bytes, SHA256 {sha256(signature).hexdigest()}')
    print(f'{elapsed:.3f}s including confirmation and USB reconnection')


if __name__ == '__main__':
    main()
