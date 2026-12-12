"""Stage only the reviewed public chain probe. Never issue boot or reset."""

import argparse
import base64
import fcntl
from hashlib import sha256
import os
from pathlib import Path
import re
import struct
import termios
import time

from nacl.bindings import crypto_sign_ed25519ph_state, crypto_sign_ed25519ph_update, crypto_sign_ed25519ph_final_verify
import baosign_uf2 as bao
from uf2_flash import drain, open_serial

ROOT = Path(__file__).resolve().parents[1]
PROBE = ROOT / 'plugins/bao1x/build/probe/probe.bin'
EXPECTED = 'cb9ffdb6034be23d40aa515a181b867c1412d05e25a80418aaea2b0a769075fd'
DEVELOPER = 'Next stage: key 3/3 (dev ) -> 60060000'


def packets(counter):
    raw = PROBE.read_bytes()
    if sha256(raw).hexdigest() != EXPECTED or counter not in (0, 1):
        raise ValueError('unreviewed probe or counter')
    image = bao.sign_baremetal_image(raw, counter)
    state = crypto_sign_ed25519ph_state()
    crypto_sign_ed25519ph_update(state, image[132:])
    crypto_sign_ed25519ph_final_verify(state, image[4:68], bao.DEV_ED25519_PUB)
    if image[768:] != raw or struct.unpack_from('<III', image, 144) != (len(raw) + 636, 6, counter):
        raise ValueError('unexpected signed fields')
    uf2 = bao.bin_to_uf2(image)
    if len(uf2) != 50 * 512:
        raise ValueError('unexpected size')
    result = []
    for index in range(50):
        address = 0x60060000 + index * 256
        packet = uf2[index * 512:(index + 1) * 512]
        header = (0x0a324655, 0x9e5d5157, 0x2000, address, 256, index, 50, 0xa7d76373)
        data = image[index * 256:(index + 1) * 256].ljust(476, b'\0')
        if packet != struct.pack('<8I476sI', *header, data, 0x0ab16f30):
            raise ValueError('unexpected UF2 record')
        result.append((address, packet))
    print('counter', counter, 'UF2 SHA256', sha256(uf2).hexdigest(), flush=True)
    return result


def command(fd, data, delay):
    remaining = data + b'\r'
    while remaining:
        sent = os.write(fd, remaining[:128])
        if not sent:
            raise OSError('short serial write')
        remaining = remaining[sent:]
        time.sleep(0.003)
    return drain(fd, delay).splitlines()


def check(fd):
    if 'bootwait is Enable' not in command(fd, b'bootwait check', 0.6):
        raise RuntimeError('recovery wait not confirmed')
    lines = command(fd, b'audit', 2)
    required = ['Board type reads as: Dabao', 'Boot partition is: Ok(PrimaryPartition)',
                'Semver is: v0.10.0-61-g5397e1b48', 'Stepping is: A0', 'Possible attack attempts: 0',
                'Boot0: key 0/0 (bao1) -> 60000000', 'Boot1: key 0/0 (bao1) -> 60020000',
                'Erase proof: erased', 'Collateral erased', '== IN DEVELOPER MODE ==',
                'Boot1 receipts OK', 'Boot1 anti-rollback OK', 'auto-audit limit: 3']
    factory = (ROOT / 'receipts/factory-state.txt').read_text().splitlines()
    hashes = [line for line in factory if re.fullmatch(r'boot[01] partition: [0-9a-f]{128}', line)]
    if len(hashes) != 2 or not all(line in lines for line in required + hashes):
        raise RuntimeError('board, recovery or factory partition mismatch')
    stages = [line for line in lines if line.startswith('Next stage')]
    if len(stages) != 1:
        raise RuntimeError('ambiguous audit')
    print('factory boot partitions match;', stages[0], flush=True)
    return stages[0]


def upload(fd, blocks):
    for address, packet in reversed(blocks):
        lines = command(fd, b'uf2 ' + base64.b64encode(packet), 0.24)
        if lines.count(f'Wrote 256 to 0x{address:x}') != 1 or any('error' in line.lower() for line in lines):
            raise RuntimeError(f'unconfirmed block at {address:#x}')
    print('confirmed blocks', len(blocks), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stage', action='store_true')
    args = parser.parse_args()
    zero, one = packets(0), packets(1)
    if zero[1:] != one[1:]:
        raise RuntimeError('counter affects other blocks')
    usb = Path('/sys/class/tty/ttyACM0/device/..')
    if [(usb / field).read_text().strip() for field in ('idVendor', 'idProduct', 'serial')] != ['1d50', '6196', 'KAX62A']:
        raise RuntimeError('wrong USB device')
    fd = open_serial('/dev/ttyACM0')
    try:
        fcntl.ioctl(fd, termios.TIOCEXCL)
        drain(fd, 0.2)
        if check(fd) != DEVELOPER:
            raise RuntimeError('expected existing developer stage')
        if args.stage:
            upload(fd, zero)
            status = check(fd)
            if status == 'Next stage did not validate: "Anti-rollback code too old, refusing image: 1"':
                upload(fd, one[:1])
                status = check(fd)
            if status != DEVELOPER:
                raise RuntimeError('probe not validated, keep board in recovery')
    finally:
        fcntl.ioctl(fd, termios.TIOCNXCL)
        os.close(fd)


if __name__ == '__main__':
    main()
