"""Validate the linked put32 function and replay RV32 boundary witnesses."""

from hashlib import sha256
import os
from pathlib import Path
import subprocess
import tempfile

from check_arena_lookup import PUT32, NATIVE, ROOT, axiom_guard, build, extract_definitions


EXPECTED = 'd4905392594c1892cc41c8c53531134fc1016efd087851c97090abf0a6155dbd'


def replay(elf):
    digest = sha256(elf.read_bytes()).hexdigest()
    if digest != EXPECTED:
        raise ValueError(f'unexpected put32 ELF: {digest}')
    roots = ['source', 'linked_word', 'ordinary', 'partial_write', 'wrapped', 'shift_required']
    mutations = [(4, 32), (18, 4), (21, 1), (32, 32), (36, 16), (50, 16), (64, 16),
                 (80, 4), (98, 1), (110, 1), (126, 16), (132, 16), (142, 32), (151, 1),
                 (171, 1), (189, 1), (200, 1)]
    proof = ['import LeanKey.Fast.Work', 'import LeanNative.Semantics.RV32StoreQuad',
             'import LeanNative.Semantics.RV32ForwardBytes', 'import LeanNative.Semantics.RV32ArenaLookup',
             'import LeanNative.Proofs.AxiomCone', 'namespace LeanKey.CheckedWord',
             extract_definitions(elf, [PUT32], None), (ROOT / 'verification/ArenaSource.lean.in').read_text(),
             (ROOT / 'verification/ArenaWord.lean.in').read_text()]
    for offset, mask in mutations:
        proof.append(f'example : bigEndianPlan.check {PUT32}PC ({PUT32}Bytes.modify {offset} (· ^^^ {mask})) '
                     '0x40000 policy 16 = false := by decide +kernel')
    proof.extend(['end LeanKey.CheckedWord', axiom_guard(['LeanKey.CheckedWord.' + name for name in roots])])
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(repo / '.lake/build/lib/lean') for repo in (ROOT, NATIVE)))
    subprocess.run(['lean', '-DwarningAsError=true', '--stdin'], cwd=ROOT, env=env,
                   input='\n'.join(proof), text=True, check=True)
    print(f'Fast.put32 ELF {digest}: all offsets and words, {len(mutations)} rejected mutations')


if __name__ == '__main__':
    subprocess.run(['lake', 'build', 'LeanNative.Semantics.RV32StoreQuad', 'LeanNative.Semantics.RV32ArenaLookup',
                    'LeanNative.Semantics.RV32ForwardBytes', 'LeanNative.Proofs.AxiomCone', 'lean-native'],
                   cwd=NATIVE, check=True)
    subprocess.run(['lake', 'build', 'LeanKey.Fast.Work'], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as directory:
        replay(build(Path(directory), entry=PUT32))
