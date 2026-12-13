"""Boot the previously staged public probe once, check WOTS, then confirm recovery."""

import argparse
import errno
import fcntl
import os
from pathlib import Path
import select
import termios
import time

from stage_probe import DEVELOPER, PROBE, check, drain, open_serial, upload
from stage_application import records


def identity(tty):
    usb = (tty / 'device').resolve(strict=True).parent
    fields = ['idVendor', 'idProduct', 'serial', 'product', 'devnum']
    vendor, product, serial, name, number = [(usb / field).read_text().strip() for field in fields]
    if (vendor, product, serial) != ('1d50', '6196', 'KAX62A'):
        raise ValueError('not the authorized board')
    return usb, name, number


def connect(tty, expected):
    if identity(tty) != expected:
        raise RuntimeError('USB identity changed')
    fd = open_serial('/dev/' + tty.name)
    try:
        fcntl.ioctl(fd, termios.TIOCEXCL)
        if identity(tty) != expected or os.fstat(fd).st_rdev != os.stat('/dev/' + tty.name).st_rdev:
            raise RuntimeError('CDC node changed')
        return fd
    except BaseException:
        os.close(fd)
        raise


def wait_for(previous, product, timeout=60, *, path_only=False):
    start = time.monotonic()
    seen = set()
    while time.monotonic() - start < timeout:
        for tty in Path('/sys/class/tty').glob('ttyACM*'):
            try:
                current = identity(tty)
                if current[0] != previous[0] or current[2] == previous[2]:
                    continue
                if current not in seen:
                    print(f'{tty.name} {current[1]} USB device {current[2]} after {time.monotonic()-start:.3f}s', flush=True)
                    seen.add(current)
                if current[1] == product:
                    if path_only:
                        path = Path('/dev') / tty.name
                        if os.access(path, os.R_OK | os.W_OK):
                            return current, path
                        continue
                    return current, connect(tty, current)
                if current[1] == 'Baochip-1x':
                    raise RuntimeError('returned to recovery before probe exchange')
            except (FileNotFoundError, PermissionError, ValueError):
                continue
            except OSError as error:
                if error.errno not in (errno.ENODEV, errno.ENXIO):
                    raise
        time.sleep(0.025)
    raise TimeoutError(f'no accessible {product} on original port')


def find_boot(root=Path('/sys/class/tty')):
    matches = []
    for tty in root.glob('ttyACM*'):
        try:
            device = identity(tty)
        except (FileNotFoundError, ValueError):
            continue
        if device[1] == 'Baochip-1x':
            matches.append((tty, device))
    if len(matches) != 1:
        raise RuntimeError(f'expected one KAX62A in boot1, found {len(matches)}')
    return matches[0]


def stage_boot(blocks, *, path_only=False):
    tty, boot = find_boot()
    fd = connect(tty, boot)
    try:
        drain(fd, 0.2)
        if check(fd) != DEVELOPER:
            raise RuntimeError('developer application not validated')
        if blocks:
            upload(fd, blocks)
            if check(fd) != DEVELOPER:
                raise RuntimeError('updated application not validated')
        if os.write(fd, b'boot\r') != 5:
            raise OSError('short boot command')
        termios.tcdrain(fd)
        print('boot command sent once', flush=True)
    finally:
        os.close(fd)
    return wait_for(boot, 'LeanKey PQ Wallet', path_only=path_only)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stage-sha256', required=True)
    args = parser.parse_args()
    app, fd = stage_boot(records(PROBE, args.stage_sha256))
    try:
        start = time.monotonic()
        if os.write(fd, b'K') != 1:
            raise OSError('short probe request')
        reply = bytearray()
        while len(reply) < 18 and time.monotonic() - start < 5:
            if select.select([fd], [], [], 0.05)[0]:
                chunk = os.read(fd, 19 - len(reply))
                if not chunk:
                    break
                reply.extend(chunk)
        print(f'probe reply {reply.hex()}, request round trip {time.monotonic()-start:.6f}s', flush=True)
        if reply != bytes.fromhex('23c5dbf731799cea624fc0a476f6d38bb1d3'):
            raise RuntimeError('public chain mismatch')
    finally:
        os.close(fd)
    _, fd = wait_for(app, 'Baochip-1x')
    try:
        drain(fd, 0.3)
        if check(fd) != DEVELOPER:
            raise RuntimeError('post-reset validation failed')
        print('PASS public chain and recovery')
    finally:
        os.close(fd)


if __name__ == '__main__':
    main()
