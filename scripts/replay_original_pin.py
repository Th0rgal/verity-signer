"""Offline replay of the public SW2 captures against the original Python oracle."""
from hashlib import sha256
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
BASE = '367a52328977379fbb6422ef1fe685c65becb202'
PIN = '86b9b9b59cb34ffb167fa28fb883d322c7a8bb67'
ORACLE = '29860b877b850ce9902ce7bb64befdba264fcb7215b154934460d0fff638ab58'
CAPTURE = 'c4695ca32e892dea01f77d1535bed0482204c3f65590545935a49e7d98fbca85'


def original(path):
    return subprocess.check_output(['git', 'show', f'{BASE}:refs/lean-sphincs/{path}'], cwd=ROOT)


def main():
    source = original('evm/sphincs.py')
    if original('PIN').decode().strip() != PIN or sha256(source).hexdigest() != ORACLE:
        raise SystemExit('Original reference identity mismatch')
    namespace = {'__name__': 'original_sphincs'}
    exec(compile(source, 'evm/sphincs.py', 'exec'), namespace)
    verify = namespace['verify']
    pk = bytes.fromhex('44912ee3d24337b15f6a4a72f5a7660a52498f47d487be44cb276ae40de787f98b48a2d3')
    msg = bytes(range(160, 196))
    for name in ('live-sw2.sig', 'live-sw2-fast.sig'):
        sig = (ROOT / 'receipts/silicon' / name).read_bytes()
        if len(sig) != 5646 or sha256(sig).hexdigest() != CAPTURE:
            raise SystemExit(f'{name}: unexpected capture')
        if not verify(pk, msg, sig):
            raise SystemExit(f'{name}: rejected')
        for label, m, s in [('message', bytes(36), sig), ('short', msg, sig[:-1]),
                            ('randomizer', msg, bytes([sig[0] ^ 1]) + sig[1:])]:
            if verify(pk, m, s):
                raise SystemExit(f'{name}: accepted changed {label}')
        print(f'PASS {PIN} {name} {CAPTURE} (1 positive, 3 negative)')


if __name__ == '__main__':
    main()
