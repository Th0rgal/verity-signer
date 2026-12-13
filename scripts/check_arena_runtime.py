"""Rebuild the standalone RV32IM arena helpers and validate their linked bytes."""

from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
NATIVE = ROOT.parent / 'lean-native'
sys.path.insert(0, str(NATIVE / 'scripts'))
from check_rv32_scalar import axiom_guard, extract_definitions


NAMES = ('lean_native_rt_byte_array_uget', 'lean_native_rt_byte_array_uset')
DIGEST = '875ecf03d7b416f9691d0694e46219876aa427c09d2bb036f9d2e8a6b3734e9c'


def replay(elf):
    digest = sha256(elf.read_bytes()).hexdigest()
    if digest != DIGEST:
        raise ValueError(f'unexpected standalone runtime ELF: {digest}')
    proof = ['import LeanNative.Semantics.RV32ArenaSource', 'import LeanNative.Proofs.AxiomCone',
             'namespace LeanKey.CheckedArena', 'open LeanNative.RV32ArenaGuard',
             extract_definitions(elf, NAMES, None)]
    roots = ['LeanNative.RV32ArenaGuard.Placed.uget', 'LeanNative.RV32ArenaGuard.Placed.uset']
    for name, store in zip(NAMES, ('false', 'true'), strict=True):
        proof.extend([f'theorem {name}_placed : Placed {name}PC {name}Bytes 0x61000000 16 {store} := by',
                      '  apply validate_correct (upper := 0x61000000) (lower := 0)',
                      '  decide +kernel'])
        roots.append(f'LeanKey.CheckedArena.{name}_placed')
        for offset in range(0, 48, 4):
            proof.append(f'example : checkImage {name}PC ({name}Bytes.modify {offset + 2} (· ^^^ 16)) '
                         f'0x61000000 0x61000000 0 16 {store} = false := by decide +kernel')
    proof.extend([(ROOT / 'verification/ArenaGuardMutant.lean.in').read_text(),
                  'end LeanKey.CheckedArena', axiom_guard(roots + ['LeanKey.CheckedArena.high_word_required'])])
    subprocess.run(['lake', 'env', 'lean', '-DwarningAsError=true', '--stdin'], cwd=NATIVE,
                   input='\n'.join(proof), text=True, check=True)
    print(f'Standalone arena ELF {digest}: two placements, 24 rejected mutations')


def main():
    subprocess.run(['lake', 'build', 'LeanNative.Semantics.RV32ArenaSource',
                    'LeanNative.Proofs.AxiomCone'], cwd=NATIVE, check=True)
    with tempfile.TemporaryDirectory() as directory:
        elf = Path(directory) / 'runtime.elf'
        subprocess.run(['clang-18', '--target=riscv32-unknown-elf', '-march=rv32im', '-mabi=ilp32',
                        '-O2', '-ffreestanding', '-nostdlib', '-fuse-ld=lld-18', '-mno-relax',
                        '-Wl,--no-relax,-Ttext=0x20000,--defsym=arena=0x61000000,-e,' + NAMES[0],
                        'plugins/bao1x/offline/arena.c', '-o', elf], cwd=ROOT, check=True)
        replay(elf)


if __name__ == '__main__':
    main()
