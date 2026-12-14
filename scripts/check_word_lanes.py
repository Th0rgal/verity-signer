"""Rebuild the RV32IM Keccak limb kernels and check actual signer lane results."""

from hashlib import sha256
import os
from pathlib import Path
import subprocess
import tempfile

from check_arena_runtime import NATIVE, ROOT, axiom_guard, extract_definitions
from check_rv32_scalar import fresh_source, generate, source_guard


SOURCE = 'LeanKey/Fast/WordLanes.lean'
NAMESPACE = 'LeanKey.Fast.WordLanes'
NAMES = ['chiWord', 'parityWord', 'thetaWord']
DIGEST = 'bd4ee2c59c155af5a905c07d8b6bf4a34bdbcbd4c3fb6f0dd26bd72536c9cc1a'


def replay(directory):
    sail_path = os.environ.get('RV32_SAIL_PATH')
    if not sail_path:
        raise SystemExit('Run through check_rv32_sail_words.sh MODEL -- python3 -B scripts/check_word_lanes.py')
    generate(directory, NAMES, str(ROOT / SOURCE), NAMESPACE)
    elf = directory / 'kernels.elf'
    snapshot = elf.read_bytes()
    if sha256(snapshot).hexdigest() != DIGEST:
        raise ValueError('unexpected Keccak word ELF')
    lean, env = fresh_source(directory, 'Spec/Fast/WordLanes.lean', ROOT)
    env['LEAN_PATH'] += os.pathsep + sail_path
    proof = ['import Spec.Fast.WordLanes', 'import FetchExecution', 'import LeanNative.Proofs.RV32Words',
             'import LeanNative.Proofs.AxiomCone', source_guard(SOURCE, NAMESPACE, NAMES),
             'namespace LeanKey.CheckedLanes', extract_definitions(elf, NAMES, NAMESPACE),
             (ROOT / 'verification/WordLanes.lean.in').read_text(), 'end LeanKey.CheckedLanes',
             axiom_guard('LeanKey.CheckedLanes.' + name for name in
                         ['checkedChi', 'checkedParity', 'chiExecution', 'parityExecution',
                          'returns', 'chiResult', 'parityResult', 'checkedTheta', 'thetaExecution',
                          'thetaResult', 'rejectLocalRotate', 'chiExit', 'parityExit', 'thetaExit',
                          'checkedMutant', 'rejectMutant']), '''
  let patched := [``LeanRV32D.Functions.legalize_trigger_privilege_modes, ``LeanRV32D.Functions.match_mcontrol6]
  let reached := LeanNative.Proofs.coneViolations (← getEnv) (fun info =>
    if patched.any (·.isPrefixOf info.name) then some "patched trigger" else none) 1000000 roots {} []
  unless reached.isEmpty do
    throwError "signer trigger dependency: {LeanNative.Proofs.renderConeViolations reached}"
''']
    subprocess.run([*lean, '--stdin'], input='\n'.join(proof), text=True, cwd=ROOT, env=env, check=True)
    if elf.read_bytes() != snapshot:
        raise ValueError('Keccak word ELF changed during checking')
    print(f'Validated both halves of chiF, col and theta: {DIGEST}')


if __name__ == '__main__':
    subprocess.run(['lake', 'build', 'LeanNative.Proofs.RV32Words', 'LeanNative.Proofs.AxiomCone',
                    'lean-native'], cwd=NATIVE, check=True)
    with tempfile.TemporaryDirectory() as scratch:
        replay(Path(scratch))
