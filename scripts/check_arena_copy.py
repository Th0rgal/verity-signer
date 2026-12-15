"""Rebuild and validate the outer Work.copy fixture across all range cases."""

from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile

from check_arena_lookup import COPY, NATIVE, ROOT, axiom_guard, build, check_work, extract_definitions


EXPECTED = 'a716f0de6880545d190b45e4c846171f2f7e3176d828ab601c79ceecd640bee6'


def replay(elf):
    digest = sha256(elf.read_bytes()).hexdigest()
    if digest != EXPECTED:
        raise ValueError(f'unexpected outer copy ELF: {digest}')
    proof = ['import LeanKey.Fast.Work', 'import LeanNative.Semantics.RV32RangeReject',
             'import LeanNative.Semantics.RV32PairEntry', 'import LeanNative.Semantics.RV32ArenaLookup',
             'import LeanNative.Semantics.RV32ArenaUpdate', 'import LeanNative.Semantics.RV32PairEntryDenied',
             'import LeanNative.Proofs.AxiomCone', 'namespace LeanKey.CheckedRange',
             extract_definitions(elf, [COPY], None), (ROOT / 'verification/ArenaSource.lean.in').read_text(),
             (ROOT / 'verification/ArenaRange.lean.in').read_text()]
    exits = [*range(28), *range(54, 78)]
    for offset in exits:
        proof.append(f'example : checkExits {COPY}PC ({COPY}Bytes.modify {offset} (· ^^^ 1)) '
                     '0x40000 0x40000 0 65536 646 1 = false := by decide +kernel')
    extra = [*range(28, 34), *range(78, 96), *range(116, 130), *range(142, 152),
             *range(156, 184), *range(200, 236)]
    for offset in extra:
        proof.append(f'example : RV32ForwardBytes.checkPairImage {COPY}PC '
                     f'({COPY}Bytes.modify {offset} (· ^^^ 1)) 0x40000 0x40000 0 16 = false := by decide +kernel')
    skipped = sorted(set(range(238)) - set(exits) - set(extra))
    proof.append(f'example : {COPY}Bytes.length = 238 := by decide +kernel')
    for offset in skipped:
        proof.append(f'example : let changed := {COPY}Bytes.modify {offset} (· ^^^ 1); '
                     f'checkExits {COPY}PC changed 0x40000 0x40000 0 65536 646 1 = true ∧ '
                     f'RV32ForwardBytes.checkPairImage {COPY}PC changed 0x40000 0x40000 0 16 = true '
                     ':= by decide +kernel')
    roots = ['linked_reject', 'linked_empty', 'overflow_rejected', 'linked_pair', 'linked_all', 'overlap',
             'source_guard_required', 'destination_guard_required', 'linked_flag', 'flag_alias',
             'linked_pair_failure', 'linked_entry_failure', 'linked_denied_flag', 'no_rollback']
    proof.extend(['end LeanKey.CheckedRange', axiom_guard(['LeanKey.CheckedRange.' + name for name in roots])])
    check_work(elf, proof, ['load', 'store', 'copyLoop', 'copy'])
    print(f'Fast.copy ELF {digest}: {len(exits) + len(extra)} rejected mutations, '
          f'{len(skipped)} accepted off-path mutations')


if __name__ == '__main__':
    subprocess.run(['lake', 'build', 'LeanNative.Semantics.RV32RangeReject', 'LeanNative.Semantics.RV32PairEntry',
                    'LeanNative.Semantics.RV32ArenaLookup', 'LeanNative.Semantics.RV32ArenaUpdate',
                    'LeanNative.Proofs.AxiomCone', 'LeanNative.Semantics.RV32PairEntryDenied',
                    'lean-native'], cwd=NATIVE, check=True)
    subprocess.run(['lake', 'build', 'LeanKey.Fast.Work'], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as directory:
        replay(build(Path(directory), entry=COPY))
