"""Replay linked checked accesses and the bounded ascending copy from Work."""

from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile

from check_arena_runtime import NATIVE, ROOT, axiom_guard, extract_definitions
from check_rv32_scalar import fresh_source, source_guard


NAME = 'l_LeanKey_Fast_load'
STORE = 'l_LeanKey_Fast_store'
LOOP = 'l_LeanKey_Fast_copyLoop'
COPY = 'l_LeanKey_Fast_copy'
PUT32 = 'l_LeanKey_Fast_put32'
EXPECTED = '53d723ec33a487398220647bee21b9176a5067627d5067a37080596fdc32e07f'


def build(out, *, entry=NAME):
    def run(*args, **kwargs):
        subprocess.run(args, cwd=out, check=True, **kwargs)

    subprocess.run(['lake', 'env', NATIVE / '.lake/build/bin/lean-native', 'emit-llvm',
                    'LeanKey/Fast/Work.lean', '-o', out / 'Work.ll'], cwd=ROOT, check=True)
    ir = (out / 'Work.ll').read_text().replace('@lp_leankey_LeanKey_Fast_', '@l_LeanKey_Fast_')
    ir = ''.join(line for line in ir.splitlines(True) if not line.startswith(('target datalayout', 'target triple')))
    clang = ['clang-18', '--target=riscv32-unknown-none-elf', '-march=rv32imac', '-mabi=ilp32', '-ffreestanding', '-c']
    run(*clang, '-Wno-override-module', '-x', 'ir', '-', '-emit-llvm', '-o', 'Work.bc', input=ir, text=True)
    run(*clang, '-O3', '-std=c99', '-Wall', '-Wextra', '-Werror', '-emit-llvm',
        ROOT / 'plugins/bao1x/offline/arena.c', '-o', 'arena-rv.bc')
    run('llvm-link-18', 'arena-rv.bc', 'Work.bc', '-o', 'all.bc')
    exports = {NAME: [NAME, STORE, LOOP], COPY: [NAME, STORE, LOOP, COPY], PUT32: [PUT32]}[entry] + ['arena']
    run('opt-18', '-passes=internalize,globaldce',
        '-internalize-public-api-list=' + ','.join(exports),
        'all.bc', '-o', 'base.bc')
    run(*clang, '-O3', '-mllvm', '-unroll-threshold=3000', '-fstack-usage', 'base.bc', '-o', 'work.o')
    run('ld.lld-18', '-e', entry, '-Ttext=0x20000', '--defsym=arena=0x40000', 'work.o', '-o', 'work.elf')
    return out / 'work.elf'


def check_work(elf, proof, names):
    source = 'LeanKey/Fast/Work.lean'
    lean, env = fresh_source(elf.parent, source, ROOT)
    proof.append(source_guard(source, 'LeanKey.Fast', names))
    subprocess.run([*lean, '--stdin'], cwd=ROOT, env=env, input='\n'.join(proof), text=True, check=True)


def replay(elf):
    digest = sha256(elf.read_bytes()).hexdigest()
    if digest != EXPECTED:
        raise ValueError(f'unexpected Work ELF: {digest}')
    proof = ['import LeanKey.Fast.Work', 'import LeanNative.Semantics.RV32ArenaLookup',
             'import LeanNative.Semantics.RV32ArenaUpdate', 'import LeanNative.Semantics.RV32ForwardEntry',
             'import LeanNative.Proofs.AxiomCone',
             'namespace LeanKey.CheckedLookup', extract_definitions(elf, [NAME, STORE, LOOP], None),
             (ROOT / 'verification/ArenaSource.lean.in').read_text(),
             (ROOT / 'verification/ArenaLookup.lean.in').read_text(),
             (ROOT / 'verification/ArenaUpdate.lean.in').read_text(),
             (ROOT / 'verification/ArenaForward.lean.in').read_text()]
    for symbol, checker, length, args in [(NAME, 'checkLookup', 32, '0'), (STORE, 'checkUpdate', 64, '646 1')]:
        for offset in range(length):
            proof.append(f'example : {checker} {symbol}PC ({symbol}Bytes.modify {offset} (· ^^^ 1)) '
                         f'0x40000 0x40000 0 16 {args} = false := by decide +kernel')
    skipped = [(18, 38), (56, 78), (84, 88), (150, 160), (174, 178), (204, 206)]
    for offset in range(206):
        expected = 'true' if any(start <= offset < end for start, end in skipped) else 'false'
        proof.append(f'example : RV32ForwardBytes.checkImage {LOOP}PC '
                     f'({LOOP}Bytes.modify {offset} (· ^^^ 1)) 0x40000 0x40000 0 16 = '
                     f'{expected} := by decide +kernel')
    roots = ['linked_load', 'fallback_required', 'linked_store', 'linked_store_flag', 'flag_position_required',
             'copy_source', 'overlap_reads_prior_write', 'linked_copy', 'copy_operand_required', 'linked_overlap']
    proof.extend(['end LeanKey.CheckedLookup', axiom_guard(['LeanKey.CheckedLookup.' + name for name in roots])])
    check_work(elf, proof, ['load', 'store', 'copyLoop'])
    print(f'Work ELF {digest}: Fast.load and Fast.store, 96 rejected mutations')
    print('Fast.copyLoop: 144 rejected mutations, 62 accepted off-path mutations')


if __name__ == '__main__':
    subprocess.run(['lake', 'build', 'LeanNative.Semantics.RV32ArenaLookup', 'LeanNative.Semantics.RV32ArenaUpdate',
                    'LeanNative.Semantics.RV32ForwardEntry', 'LeanNative.Proofs.AxiomCone',
                    'lean-native'], cwd=NATIVE, check=True)
    subprocess.run(['lake', 'build', 'LeanKey.Fast.Work'], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as directory:
        replay(build(Path(directory)))
