from hashlib import sha256
from pathlib import Path
import os
import sys

root = Path(os.environ['ROOT'])
sys.path[:0] = [str(root / 'scripts'), str(root / 'refs/lean-sphincs/evm')]
import gen_scheme_kat
import sphincs

blocks = gen_scheme_kat.collect((root / 'refs/lean-sphincs/formal/Tests/Spec.lean').read_text())
public, expected = [bytes.fromhex(''.join(blocks[name]['hex'])) for name in ('publicKey', 'signature')]
signature = Path('qemu.sig').read_bytes()
if len(signature) != 5646 or signature != expected or not sphincs.verify(public, bytes(range(160, 196)), signature):
    raise SystemExit('RV32 demo signature mismatch')
print('PASS QEMU RV32 completeDemo simulated final journal ticket', sha256(signature).hexdigest())
