#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
export ROOT=$PWD
(cd refs/lean-sphincs && sha256sum --check SHA256SUMS)
cd plugins/bao1x/build/chain
for source in ../../hal/device.c ../../offline/{device_fixture,arena}.c; do
    name=$(basename "$source" .c)
    clang-18 -std=c99 -O3 -Wall -Wextra -Werror -emit-llvm -c "$source" -o "$name-test.bc"
done
llvm-link-18 {arena,device,device_fixture}-test.bc \
    {Lanes,Permute,Sponge,Chain,Work,Wots,Fors,Signer,Demo,Journal,Device}.ll -o device-all.bc
opt-18 -passes='internalize,globaldce' -internalize-public-api-list=main device-all.bc -o device-base.bc
clang-18 -O3 -mllvm -unroll-threshold=10000 device-base.bc -o device-test
python3 -B - <<'PY'
from pathlib import Path
from subprocess import run
import os
import pty
import select
import subprocess
import sys
from tempfile import TemporaryDirectory

root = Path(os.environ['ROOT'])
sys.path[:0] = [str(root / 'scripts'), str(root / 'refs/lean-sphincs/evm')]
import gen_scheme_kat
import sphincs

blocks = gen_scheme_kat.collect((root / 'refs/lean-sphincs/formal/Tests/Spec.lean').read_text())
public, expected = [bytes.fromhex(''.join(blocks[name]['hex'])) for name in ('publicKey', 'signature')]
message = bytes(range(160, 196))
for mode in ('ok', 'held', 'cancel', 'short', 'long', 'wrong', 'exhausted', 'torn', 'read-error',
             'before-write', 'after-write', 'reset', 'stale', 'button-drop'):
    data = {'short': message[:-1], 'long': message + b'!', 'wrong': bytes(36)}.get(mode, message)
    reply = run(['./device-test', mode], input=data, capture_output=True, timeout=30, check=True).stdout
    if reply != (expected if mode == 'ok' else b'') or (reply and not sphincs.verify(public, message, reply)):
        raise SystemExit(f'bad response: {mode}')
    print(f'PASS simulated adapter {mode}: {len(reply)} bytes')

with TemporaryDirectory() as work:
    path = Path(work) / 'message'
    path.write_bytes(message)
    master, slave = pty.openpty()
    try:
        command = [sys.executable, '-B', str(root / 'scripts/device_sign.py'), '--tty', os.ttyname(slave),
                   '--public-key', public.hex(), '--message', str(path), '--timeout', '15']
        with subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as client:
            try:
                request = bytearray()
                while len(request) < 36:
                    if not select.select([master], [], [], 3)[0]:
                        raise SystemExit('client sent no complete request')
                    request.extend(os.read(master, 4096))
                if request != message:
                    raise SystemExit('client changed message')
                reply = run(['./device-test', 'ok'], input=request, capture_output=True,
                            check=True, timeout=10).stdout
                for start in range(0, len(reply), 512):
                    chunk = reply[start:start + 512]
                    if os.write(master, chunk) != len(chunk):
                        raise SystemExit('short PTY write')
                output, error = client.communicate(timeout=5)
                if client.returncode or output != expected or select.select([master], [], [], 0)[0]:
                    raise SystemExit(f'bad CLI response or retry: {error!r}')
            finally:
                if client.poll() is None:
                    client.kill()
    finally:
        os.close(slave)
        os.close(master)
print('PASS CLI over PTY, simulated USB/button/journal, Lean signer and Python verification')
PY
