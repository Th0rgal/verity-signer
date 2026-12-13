"""Rebuild and validate the outer Work.copy fixture across all range cases."""

from hashlib import sha256
import os
from pathlib import Path
import subprocess
import tempfile

from check_arena_lookup import COPY, NATIVE, ROOT, axiom_guard, build, extract_definitions


EXPECTED = 'a716f0de6880545d190b45e4c846171f2f7e3176d828ab601c79ceecd640bee6'


def replay(elf):
    digest = sha256(elf.read_bytes()).hexdigest()
    if digest != EXPECTED:
        raise ValueError(f'unexpected outer copy ELF: {digest}')
    proof = ['import LeanKey.Fast.Work', 'import LeanNative.Semantics.RV32RangeReject',
             'import LeanNative.Semantics.RV32PairEntry', 'import LeanNative.Semantics.RV32ArenaLookup',
             'import LeanNative.Semantics.RV32ArenaUpdate',
             'import LeanNative.Proofs.AxiomCone', 'namespace LeanKey.CheckedRange',
             extract_definitions(elf, [COPY], None), (ROOT / 'verification/ArenaSource.lean.in').read_text(),
             (ROOT / 'verification/ArenaRange.lean.in').read_text()]
    for offset in [*range(28), *range(54, 78)]:
        proof.append(f'example : checkExits {COPY}PC ({COPY}Bytes.modify {offset} (· ^^^ 1)) '
                     '0x40000 0x40000 0 65536 646 1 = false := by decide +kernel')
    extra = [*range(28, 34), *range(78, 96), *range(116, 130), *range(142, 152),
             *range(156, 184), *range(200, 236)]
    for offset in extra:
        proof.append(f'example : RV32ForwardBytes.checkPairImage {COPY}PC '
                     f'({COPY}Bytes.modify {offset} (· ^^^ 1)) 0x40000 0x40000 0 16 = false := by decide +kernel')
    roots = ['linked_reject', 'linked_empty', 'overflow_rejected', 'linked_pair', 'linked_all', 'overlap']
    proof.extend(['end LeanKey.CheckedRange', axiom_guard(['LeanKey.CheckedRange.' + name for name in roots])])
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(repo / '.lake/build/lib/lean') for repo in (ROOT, NATIVE)))
    subprocess.run(['lean', '-DwarningAsError=true', '--stdin'], cwd=ROOT, env=env,
                   input='\n'.join(proof), text=True, check=True)
    print(f'Fast.copy ELF {digest}: {52 + len(extra)} rejected mutations across all range cases')


if __name__ == '__main__':
    subprocess.run(['lake', 'build', 'LeanNative.Semantics.RV32RangeReject', 'LeanNative.Semantics.RV32PairEntry',
                    'LeanNative.Semantics.RV32ArenaLookup', 'LeanNative.Semantics.RV32ArenaUpdate',
                    'LeanNative.Proofs.AxiomCone',
                    'lean-native'], cwd=NATIVE, check=True)
    subprocess.run(['lake', 'build', 'LeanKey.Fast.Work'], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as directory:
        replay(build(Path(directory), outer=True))
