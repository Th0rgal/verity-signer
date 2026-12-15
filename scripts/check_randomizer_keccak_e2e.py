"""Replay and verify unconditional end-to-end randomizer Keccak-256 execution (0x10010 -> 0x15ef0)."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
NATIVE = Path(os.environ.get('LEAN_NATIVE_DIR', str(ROOT.parent / 'lean-native'))).resolve()
sys.path.insert(0, str(NATIVE / 'scripts'))
from check_rv32_scalar import axiom_guard, load_table, source_guard


DIGEST = 'd9c679a7834ed470f403f1a3d94a9a56f99af5a6af3b9f4328d28ded7b8b21ad'
ENTRY, ENTRY_SIZE = 0x10010, 42
TARGET, TARGET_SIZE = 0x1568e, 16034
DEC, DEC_SIZE = 0x10000, 16
FILL, FILL_SIZE = 0x19530, 42
PERMUTE_PC, PERMUTE_SIZE = 0x1003a, 3720
RODATA_PC, RODATA_SIZE = 0x1a59c, 0xb4
SQUEEZE_PC, SQUEEZE_SIZE = 0x15dd0, 288
ENTRY_MODULES = (
    'LeanNative.Semantics.RV32RoleGuard', 'LeanNative.Semantics.RV32ShiftTail',
    'LeanNative.Semantics.RV32CompressedSave', 'LeanNative.Semantics.RV32BoundedPair',
    'LeanNative.Semantics.RV32MaxGuard', 'LeanNative.Semantics.RV32AffineInit',
    'LeanNative.Semantics.RV32AffineMatch', 'LeanNative.Semantics.RV32PairUpdate',
    'LeanNative.Semantics.RV32GatherLoop', 'LeanNative.Semantics.RV32Buffers',
    'LeanNative.Semantics.RV32FixedCall', 'LeanNative.Semantics.RV32FillSetup',
    'LeanNative.Semantics.RV32FillLoop', 'LeanNative.Semantics.RV32FillFinish',
    'LeanNative.Semantics.RV32CompressedRestore', 'LeanNative.Semantics.RV32LiteralStores',
    'LeanNative.Semantics.RV32ByteStream', 'LeanNative.Semantics.RV32PartialFill',
    'LeanNative.Semantics.RV32BytePath', 'LeanNative.Proofs.RV32ByteValue',
    'LeanNative.Proofs.AxiomCone',
)
PERMUTE_MODULES = ('LeanNative.Semantics.RV32MappedPermissions', 'LeanNative.Semantics.RV32SymEval',
                   'LeanNative.Proofs.AxiomCone')
ENTRY_FILES = ('CheckedEntry.lean.in', 'CheckedMessage.lean.in', 'CheckedReadback.lean.in',
               'CheckedCapture.lean.in', 'CheckedRefusal.lean.in', 'ContextSource.lean.in',
               'CheckedContext.lean.in', 'RandomizerSource.lean.in', 'CheckedStaging.lean.in',
               'CheckedPayload.lean.in', 'CheckedClear.lean.in', 'AbsorbSource.lean.in',
               'CheckedAbsorb.lean.in', 'CheckedLanes.lean.in', 'CheckedPermuteCall.lean.in',
               'SqueezeSource.lean.in', 'CheckedSqueeze.lean.in')
PERMUTE_FILES = ('CheckedPermuteRounds.lean.in', 'CheckedPermuteTrp.lean.in',
                 'CheckedPermuteChiIota.lean.in', 'CheckedPermute.lean.in')
ROOTS = (
    'LeanKey.CheckedEntry.randomizerKeccakE2ERun',
    'LeanKey.CheckedEntry.romProtectedWitness',
    'LeanKey.CheckedEntry.e2eCodeSlicesWitness',
)


def extract(image):
    if sha256(image).hexdigest() != DIGEST:
        raise ValueError(f'unexpected chain.elf hash: {sha256(image).hexdigest()}')
    loads = load_table(image, byte_loader=False)
    report, = json.loads(subprocess.check_output([
        'llvm-readobj-18', '--elf-output-style=JSON', '--file-headers', '--sections', '--symbols', '-'
    ], input=image))
    header = report['ElfHeader']
    if (report['FileSummary']['Format'] != 'elf32-littleriscv' or header['Entry'] != ENTRY
            or header['Type'] != 'Executable (0x2)' or header['Flags']['Value'] != 1):
        raise ValueError('expected RV32IMAC executable')
    sections = [row['Section'] for row in report['Sections']]
    text, = [s for s in sections if s['Name']['Name'] == '.text']
    if text['Type']['Name'] != 'SHT_PROGBITS' or text['Flags']['Value'] != 6:
        raise ValueError('expected executable .text')
    rodata, = [s for s in sections if s['Name']['Name'] == '.rodata']
    if (rodata['Type']['Name'] != 'SHT_PROGBITS' or rodata['Flags']['Value'] != 2
            or (rodata['Address'], rodata['Size']) != (RODATA_PC, RODATA_SIZE)):
        raise ValueError('unexpected .rodata placement')

    def fn_off(name, binding, pc, size):
        sym, = [row['Symbol'] for row in report['Symbols'] if row['Symbol']['Name']['Name'] == name]
        end = pc + size
        if (sym['Section']['Value'] != text['Index'] or sym['Type']['Name'] != 'Function'
                or sym['Binding']['Name'] != binding or sym['Other']['Value'] != 0
                or (sym['Value'], sym['Size']) != (pc, size)
                or not text['Address'] <= pc < end <= text['Address'] + text['Size']):
            raise ValueError(f'unexpected {name} placement')
        off = text['Offset'] + pc - text['Address']
        if not any(flags == 5 and addr <= pc < end <= addr + length and off == lo + pc - addr
                   for lo, addr, length, flags in loads):
            raise ValueError(f'{name} is not file-backed in RX segment')
        return off

    entry_off = fn_off('checked_entry', 'Global', ENTRY, ENTRY_SIZE)
    target = fn_off('l_LeanKey_Fast_completeCheckedF', 'Local', TARGET, TARGET_SIZE)
    dec = fn_off('lean_native_rt_dec', 'Local', DEC, DEC_SIZE)
    fill = fn_off('__wrap_memset', 'Global', FILL, FILL_SIZE)
    perm_off = fn_off('l_LeanKey_Fast_permute', 'Local', PERMUTE_PC, PERMUTE_SIZE)
    rom_off = rodata['Offset']
    if not any(flags in (4, 5) and addr <= RODATA_PC < RODATA_PC + RODATA_SIZE <= addr + length
               and rom_off == lo + RODATA_PC - addr for lo, addr, length, flags in loads):
        raise ValueError('.rodata is not file-backed in read-only segment')

    def sub(pc, size):
        off = target + pc - TARGET
        if not target <= off < off + size <= target + TARGET_SIZE:
            raise ValueError(f'slice {pc:#x}+{size} outside completeCheckedF')
        return image[off:off + size]

    entry = image[entry_off:entry_off + ENTRY_SIZE]
    perm_code = image[perm_off:perm_off + PERMUTE_SIZE]
    if entry[40:] != b'\x00\x00' or perm_code[-2:] != b'\x00\x00':
        raise ValueError('expected 0x0000 traps at entry/permute ends')
    entry_slices = {
        'entry': entry, 'prologue': sub(TARGET, 28), 'pair': sub(0x156aa, 38),
        'guard': sub(0x1571c, 32), 'init': sub(0x1573c, 14), 'loop': sub(0x1574a, 30),
        'update': sub(0x15768, 28), 'gatherInit': sub(0x15784, 26), 'gatherCopy': sub(0x1579e, 20),
        'gatherSelect': sub(0x157b2, 22), 'decGuard': image[dec:dec + DEC_SIZE],
        'decCall': sub(0x156aa + 38, 12), 'fillCall': sub(0x156aa + 50, 16),
        'fillGuard': image[fill:fill + 28], 'fillLoop': image[fill + 28:fill + 40],
        'finish': sub(0x156aa + 66, 18), 'restore': sub(0x156aa + 84, 0x1571c - (0x156aa + 84)),
        'context': sub(0x157d8, 252), 'staging': sub(0x158d4, 428), 'payload': sub(0x15a80, 456),
        'clearCall': sub(0x15c48, 12), 'absorb': sub(0x15c54, 380),
        'squeeze': sub(SQUEEZE_PC, SQUEEZE_SIZE),
    }
    return entry_slices, perm_code, image[rom_off:rom_off + RODATA_SIZE]


def fmt_bytes(data):
    return '[' + ', '.join(f'0x{b:02x}' for b in data) + ']'


def signer_sources():
    paths = [ROOT / name for name in ('lakefile.lean', 'lean-toolchain', 'lake-manifest.json', 'Spec.lean')]
    for package in ('LeanKey', 'Spec'):
        paths.extend((ROOT / package).rglob('*.lean'))
    return {path.relative_to(ROOT): path.read_bytes() for path in paths}


def build_entry_source(entry_slices):
    return '\n'.join([
        *(f'import {m}' for m in ENTRY_MODULES),
        'import Spec.Fast.CheckedCleanup',
        source_guard('LeanKey/Fast/Journal.lean', 'LeanKey.Fast.Journal',
                     ['standardLimit', 'coherent', 'recover', 'propose', 'target', 'acknowledge']),
        source_guard('LeanKey/Fast/Demo.lean', 'LeanKey.Fast', ['demoTicket', 'matchesDemo']),
        source_guard('LeanKey/Fast/Device.lean', 'LeanKey.Fast', ['prepareDemo']),
        source_guard('LeanKey/Fast/Verify.lean', 'LeanKey.Fast', ['capturePublic', 'captureLoop']),
        source_guard('Spec/Fast/Verify.lean', 'Spec.Fast', ['publicOffset', 'publicSnapshot', 'capturePublic_exact']),
        source_guard('LeanKey/Fast/CheckedProvision.lean', 'LeanKey.Fast', ['completeCheckedF']),
        source_guard('Spec/Fast/Dispatch.lean', 'Spec.Fast.Journal', ['enters']),
        source_guard('LeanKey/Fast/Signer.lean', 'LeanKey.Fast', ['contextF', 'randomizerF', 'selectF']),
        source_guard('Spec/Fast/Inputs.lean', 'Spec.Fast', ['context_writes', 'randomizer_input']),
        source_guard('LeanKey/Params.lean', 'LeanKey', ['FRAME', 'CONTEXT', 'keccak256', 'N']),
        source_guard('LeanKey/Fast/Work.lean', 'LeanKey.Fast', ['hashAt', 'hashWork']),
        source_guard('Spec/Fast/Work.lean', 'Spec.Fast', ['hashWork_keccak']),
        source_guard('LeanKey/Fast/Sponge.lean', 'LeanKey.Fast', ['squeezeF', 'sponge']),
        source_guard('Spec/Fast/Sponge.lean', 'Spec.Fast', ['squeezeF_spec', 'sponge_keccak256']),
        source_guard('LeanKey/Keccak.lean', 'LeanKey.Keccak',
                     ['padBlock', 'absorbBlock', 'keccak256', 'digestBytes', 'rateBytes']),
        'namespace LeanKey.CheckedEntry',
        f'def entryPC : UInt32 := 0x{ENTRY:x}',
        f'def targetPC : UInt32 := 0x{TARGET:x}',
        f'def squeezePC : UInt32 := 0x{SQUEEZE_PC:x}',
        *(f'def {name}Bytes : List UInt8 := {fmt_bytes(code)}' for name, code in entry_slices.items()),
        *((ROOT / 'verification' / name).read_text() for name in ENTRY_FILES),
        'end LeanKey.CheckedEntry',
    ])


def build_permute_source(perm_code, perm_rom):
    return '\n'.join([
        *(f'import {m}' for m in PERMUTE_MODULES),
        'import Spec.Fast.Permute',
        'import PermuteSpecAnf',
        source_guard('LeanKey/Fast/Permute.lean', 'LeanKey.Fast',
                     ['rotF', 'rhoF', 'rcF', 'piDst', 'col', 'theta', 'trp', 'chiF', 'roundsF', 'permute']),
        source_guard('Spec/Fast/Permute.lean', 'Spec.Fast', ['view', 'permute_view']),
        source_guard('LeanKey/Keccak.lean', 'LeanKey.Keccak', ['keccakF1600']),
        'namespace LeanKey.CheckedPermute',
        f'def permuteCodeBytes : List UInt8 := {fmt_bytes(perm_code)}',
        f'def permuteRomBytes : List UInt8 := {fmt_bytes(perm_rom)}',
        *((ROOT / 'verification' / name).read_text() for name in PERMUTE_FILES),
        'end LeanKey.CheckedPermute',
    ])


def replay(elf):
    image = elf.read_bytes()
    entry_slices, perm_code, perm_rom = extract(image)
    sources = signer_sources()
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp)
        for path, content in sources.items():
            target = directory / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(content)
        env = dict(os.environ, LEAN_PATH='', LEAN_SRC_PATH='')
        subprocess.run(['lake', 'build', 'Spec.Fast.CheckedCleanup', 'Spec.Fast.Permute'],
                       cwd=directory, env=env, check=True)
        mod_dir = directory / 'mods'
        mod_dir.mkdir()
        env['LEAN_PATH'] = os.pathsep.join([
            str(mod_dir),
            str(directory / '.lake/build/lib/lean'),
            str(NATIVE / '.lake/build/lib/lean'),
            str(NATIVE / '.lake/packages/lean-sys/.lake/build/lib/lean'),
        ])
        lean_cmd = ['lean', '-j1', '-DwarningAsError=true']
        subprocess.run([*lean_cmd, '-o', str(mod_dir / 'PermuteSpecAnf.olean'),
                        str(ROOT / 'verification/PermuteSpecAnf.lean')], cwd=ROOT, env=env, check=True)
        perm_src = mod_dir / 'CheckedPermuteModule.lean'
        perm_src.write_text(build_permute_source(perm_code, perm_rom))
        subprocess.run([*lean_cmd, '-o', str(mod_dir / 'CheckedPermuteModule.olean'), str(perm_src)],
                       cwd=mod_dir, env=env, check=True)
        entry_src = mod_dir / 'CheckedEntrySqueezeModule.lean'
        entry_src.write_text(build_entry_source(entry_slices))
        subprocess.run([*lean_cmd, '-o', str(mod_dir / 'CheckedEntrySqueezeModule.olean'), str(entry_src)],
                       cwd=mod_dir, env=env, check=True)
        e2e_proof = '\n'.join([
            'import LeanNative.Semantics.RV32MappedPermissions',
            'import LeanNative.Proofs.AxiomCone',
            'import CheckedEntrySqueezeModule',
            'import CheckedPermuteModule',
            'set_option autoImplicit false',
            'namespace LeanKey.CheckedEntry',
            (ROOT / 'verification/CheckedRandomizerKeccak.lean.in').read_text(),
            'end LeanKey.CheckedEntry',
            axiom_guard(ROOTS),
        ])
        subprocess.run([*lean_cmd, '--stdin'], cwd=mod_dir, input=e2e_proof, text=True, check=True, env=env)
        if signer_sources() != sources:
            raise ValueError('signer sources changed during checking')
    if elf.read_bytes() != image:
        raise ValueError('chain.elf changed during checking')
    print(f'PASS randomizer_keccak_e2e: {ENTRY:#x} -> {PERMUTE_PC:#x} -> {SQUEEZE_PC:#x} -> 0x15ef0 '
          f'(steps + 495390), {PERMUTE_SIZE} permute bytes + {RODATA_SIZE} .rodata bytes + '
          f'{SQUEEZE_SIZE} squeeze bytes, ELF {DIGEST}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('elf', type=Path)
    replay(parser.parse_args().elf)
