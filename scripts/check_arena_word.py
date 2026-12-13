"""Check put32 source refinement and concrete RV32 execution witnesses."""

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
    roots = ['source', 'ordinary', 'partial_write', 'wrapped']
    proof = ['import LeanKey.Fast.Work', 'import LeanNative.Semantics.RV32CheckedStores',
             'import LeanNative.Semantics.RV32ForwardBytes', 'import LeanNative.Semantics.RV32ArenaLookup',
             'import LeanNative.Proofs.AxiomCone', 'namespace LeanKey.CheckedWord',
             extract_definitions(elf, [PUT32], None), (ROOT / 'verification/ArenaSource.lean.in').read_text(),
             (ROOT / 'verification/ArenaWord.lean.in').read_text(), 'end LeanKey.CheckedWord',
             axiom_guard(['LeanKey.CheckedWord.' + name for name in roots])]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(repo / '.lake/build/lib/lean') for repo in (ROOT, NATIVE)))
    subprocess.run(['lean', '-DwarningAsError=true', '--stdin'], cwd=ROOT, env=env,
                   input='\n'.join(proof), text=True, check=True)
    print(f'Fast.put32 ELF {digest}: source refinement and three concrete execution witnesses')


if __name__ == '__main__':
    subprocess.run(['lake', 'build', 'LeanNative.Semantics.RV32CheckedStores', 'LeanNative.Semantics.RV32ArenaLookup',
                    'LeanNative.Semantics.RV32ForwardBytes', 'LeanNative.Proofs.AxiomCone', 'lean-native'],
                   cwd=NATIVE, check=True)
    subprocess.run(['lake', 'build', 'LeanKey.Fast.Work'], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as directory:
        replay(build(Path(directory), entry=PUT32))
