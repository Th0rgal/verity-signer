"""Exercise the allocator-free Lean LLVM path with disposable inputs only."""

from hashlib import sha256
from pathlib import Path
from random import Random
from subprocess import run
import sys
from time import monotonic

root = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(root / 'refs/lean-sphincs/evm'))
sys.path.insert(0, str(root / 'scripts'))
import gen_scheme_kat
import sphincs

blocks = gen_scheme_kat.collect((root / 'refs/lean-sphincs/formal/Tests/Spec.lean').read_text())
fixture = {name: bytes.fromhex(''.join(blocks[name]['hex'])) for name in ('publicKey', 'signature')}
rng = Random(20261212)
for message in (bytes(range(160, 196)), bytes(36)):
    raw = run(['./host', '--demo'], input=bytes(range(128, 160)) + message,
              capture_output=True, check=True).stdout
    if raw != (fixture['signature'] if message[0] == 160 else b''):
        raise AssertionError('wrong last-ticket demo response')
print('PASS demo: simulated final ticket, exact signature, wrong-message silence, arena cleanup')
for index, seed in enumerate([bytes(range(0x80, 0xa0)), rng.randbytes(32)]):
    messages = [bytes(range(0xa0, 0xc4)), bytes(36), bytes([255]) * 36, rng.randbytes(36)]
    messages.append(messages[0])
    started = monotonic()
    raw = run(['./host'], input=seed + b''.join(messages), capture_output=True, check=True).stdout
    print(f'key {index}: keygen + {len(messages)} signatures in {monotonic() - started:.3f}s')
    if len(raw) != 36 + len(messages) * 5646:
        raise AssertionError('unexpected output length')
    public = raw[:36]
    if index == 0 and public != fixture['publicKey']:
        raise AssertionError(f'public key mismatch: {public.hex()}')
    signatures = [raw[pos:pos + 5646] for pos in range(36, len(raw), 5646)]
    if index == 0 and signatures[0] != fixture['signature']:
        first = next(pos for pos, pair in enumerate(zip(signatures[0], fixture['signature'])) if pair[0] != pair[1])
        raise AssertionError(f'first signature mismatch at {first}')
    if signatures[0] != signatures[-1]:
        raise AssertionError('non-deterministic repeat')
    for message, signature in zip(messages, signatures):
        if not sphincs.verify(public, message, signature):
            raise AssertionError('oracle rejected signature')
        changed = signature[:-1] + bytes([signature[-1] ^ 1])
        if sphincs.verify(public, message, changed):
            raise AssertionError('oracle accepted corruption')
        print('PASS', sha256(signature).hexdigest())
