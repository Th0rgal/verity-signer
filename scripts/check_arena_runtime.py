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
    proof = ['import LeanNative.Semantics.RV32ArenaOutcomes', 'import LeanNative.Semantics.RV32ArenaControl',
             'import LeanNative.Proofs.AxiomCone',
             'namespace LeanKey.CheckedArena', 'open LeanNative.RV32ArenaGuard',
             extract_definitions(elf, NAMES, None)]
    roots = ['LeanNative.RV32ArenaGuard.Placed.' + name for name in
             ('uget', 'uset', 'uget_outcome', 'uset_outcome', 'failure', 'index_rejected', 'source_rejected',
              'accepted_control', 'masked_first_exit', 'first_exit', 'rejected_control')]
    for name, store in zip(NAMES, ('false', 'true'), strict=True):
        proof.extend([f'theorem {name}_placed : Placed {name}PC {name}Bytes 0x61000000 16 {store} := by',
                      '  apply validate_correct (upper := 0x61000000) (lower := 0)',
                      '  decide +kernel'])
        roots.append(f'LeanKey.CheckedArena.{name}_placed')
        proof.extend([f'theorem {name}_widths : LeanNative.RV32Scalar.widthCheck false {name}Bytes = true := by',
                      f'  apply checked_widths (pc := {name}PC) (base := 0x61000000) (bits := 16)',
                      f'    (upper := 0x61000000) (lower := 0) (store := {store})',
                      '  decide +kernel'])
        roots.append(f'LeanKey.CheckedArena.{name}_widths')
        mutations = [(offset, 1) for offset in range(48)] + [(offset, 16) for offset in range(2, 48, 4)]
        for offset, mask in mutations:
            proof.append(f'example : checkImage {name}PC ({name}Bytes.modify {offset} (· ^^^ {mask})) '
                         f'0x61000000 0x61000000 0 16 {store} = false := by decide +kernel')
    roots.extend('LeanKey.CheckedArena.' + name for name in
                 ('high_word_required', 'load_high_word_required', 'last_load', 'last_store', 'denied_store',
                  'denied_load', 'high_guard_stop', 'high_guard_next', 'past_end_stop'))
    proof.extend([(ROOT / 'verification/ArenaGuardMutant.lean.in').read_text(),
                  'end LeanKey.CheckedArena', axiom_guard(roots)])
    subprocess.run(['lake', 'env', 'lean', '-DwarningAsError=true', '--stdin'], cwd=NATIVE,
                   input='\n'.join(proof), text=True, check=True)
    print(f'Standalone arena ELF {digest}: two placements, {len(NAMES) * len(mutations)} rejected mutations')


def main():
    subprocess.run(['lake', 'build', 'LeanNative.Semantics.RV32ArenaOutcomes',
                    'LeanNative.Semantics.RV32ArenaControl',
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
