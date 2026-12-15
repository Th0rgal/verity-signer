"""Replay and verify linked 24-round `l_LeanKey_Fast_permute` from `chain.elf`."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
NATIVE = Path(os.environ.get('LEAN_NATIVE_DIR', str(ROOT.parent / 'lean-native'))).resolve()
sys.path.insert(0, str(NATIVE / 'scripts'))
from check_rv32_scalar import axiom_guard, load_table, source_guard


DIGEST = 'd9c679a7834ed470f403f1a3d94a9a56f99af5a6af3b9f4328d28ded7b8b21ad'
ENTRY = 0x10010
PERMUTE_PC, PERMUTE_SIZE = 0x1003a, 3720
RODATA_PC, RODATA_SIZE = 0x1a59c, 0xb4
MODULES = (
    'LeanNative.Semantics.RV32MappedPermissions',
    'LeanNative.Semantics.RV32SymEval',
    'LeanNative.Proofs.AxiomCone',
)
ROOTS = (
    'LeanKey.CheckedPermute.validPermuteLayout',
    'LeanKey.CheckedPermute.validPrologue',
    'LeanKey.CheckedPermute.validTrpInit',
    'LeanKey.CheckedPermute.validTrp0',
    'LeanKey.CheckedPermute.validTrp1',
    'LeanKey.CheckedPermute.validTrp2',
    'LeanKey.CheckedPermute.validTrp3',
    'LeanKey.CheckedPermute.validTrp4',
    'LeanKey.CheckedPermute.validTrp',
    'LeanKey.CheckedPermute.validChiInit',
    'LeanKey.CheckedPermute.validChi',
    'LeanKey.CheckedPermute.validIota',
    'LeanKey.CheckedPermute.validEpilogue',
    'LeanKey.CheckedPermute.oneRoundRun',
    'LeanKey.CheckedPermute.permuteRun',
    'LeanKey.CheckedPermute.rejectPermuteTextMutant',
    'LeanKey.CheckedPermute.rejectPermuteRodataMutant',
    'LeanKey.CheckedPermute.rejectPermute',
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

    sym, = [row['Symbol'] for row in report['Symbols']
            if row['Symbol']['Name']['Name'] == 'l_LeanKey_Fast_permute']
    end = PERMUTE_PC + PERMUTE_SIZE
    if (sym['Section']['Value'] != text['Index'] or sym['Type']['Name'] != 'Function'
            or sym['Binding']['Name'] != 'Local' or sym['Other']['Value'] != 0
            or (sym['Value'], sym['Size']) != (PERMUTE_PC, PERMUTE_SIZE)
            or not text['Address'] <= PERMUTE_PC < end <= text['Address'] + text['Size']):
        raise ValueError('unexpected l_LeanKey_Fast_permute placement')
    code_off = text['Offset'] + PERMUTE_PC - text['Address']
    if not any(flags == 5 and addr <= PERMUTE_PC < end <= addr + length
               and code_off == off + PERMUTE_PC - addr
               for off, addr, length, flags in loads):
        raise ValueError('l_LeanKey_Fast_permute is not file-backed in RX segment')

    rom_off = rodata['Offset']
    rom_end = RODATA_PC + RODATA_SIZE
    if not any(flags in (4, 5) and addr <= RODATA_PC < rom_end <= addr + length
               and rom_off == off + RODATA_PC - addr
               for off, addr, length, flags in loads):
        raise ValueError('.rodata jump tables are not file-backed in read-only segment')

    code = image[code_off:code_off + PERMUTE_SIZE]
    rom = image[rom_off:rom_off + RODATA_SIZE]
    if code[-2:] != b'\x00\x00':
        raise ValueError('expected 0x0000 trap at end of l_LeanKey_Fast_permute')
    return code, rom


def signer_sources():
    paths = [ROOT / name for name in ('lakefile.lean', 'lean-toolchain', 'lake-manifest.json')]
    for package in ('LeanKey', 'Spec'):
        paths.extend((ROOT / package).rglob('*.lean'))
    return {path.relative_to(ROOT): path.read_bytes() for path in paths}


def check_snapshot(proof_text):
    sources = signer_sources()
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp)
        for path, content in sources.items():
            target = directory / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(content)
        env = dict(os.environ, LEAN_PATH='', LEAN_SRC_PATH='')
        subprocess.run(['lake', 'build', 'Spec.Fast.Permute'], cwd=directory, env=env, check=True)
        native_lib = NATIVE / '.lake/build/lib/lean'
        sys_lib = NATIVE / '.lake/packages/lean-sys/.lake/build/lib/lean'
        signer_lib = directory / '.lake/build/lib/lean'
        anf_dir = directory / 'anf'
        anf_dir.mkdir()
        spec_src = ROOT / 'verification/PermuteSpecAnf.lean'
        spec_olean = anf_dir / 'PermuteSpecAnf.olean'
        env['LEAN_PATH'] = os.pathsep.join([str(anf_dir), str(signer_lib), str(native_lib), str(sys_lib)])
        subprocess.run(['lean', '-DwarningAsError=true', '-o', str(spec_olean), str(spec_src)],
                       cwd=ROOT, env=env, check=True)
        subprocess.run(['lake', 'env', 'lean', '-j1', '-DwarningAsError=true', '--stdin'],
                       cwd=NATIVE, input=proof_text, text=True, check=True, env=env)
        if signer_sources() != sources:
            raise ValueError('signer sources changed during checking')


def format_bytes(data):
    return '[' + ', '.join(f'0x{b:02x}' for b in data) + ']'


def replay(elf):
    image = elf.read_bytes()
    code, rom = extract(image)
    proof = [
        *(f'import {m}' for m in MODULES),
        'import Spec.Fast.Permute',
        'import PermuteSpecAnf',
        source_guard('LeanKey/Fast/Permute.lean', 'LeanKey.Fast',
                     ['rotF', 'rhoF', 'rcF', 'piDst', 'col', 'theta', 'trp', 'chiF', 'roundsF', 'permute']),
        source_guard('Spec/Fast/Permute.lean', 'Spec.Fast', ['view', 'permute_view']),
        source_guard('LeanKey/Keccak.lean', 'LeanKey.Keccak', ['keccakF1600']),
        'namespace LeanKey.CheckedPermute',
        f'def permuteCodeBytes : List UInt8 := {format_bytes(code)}',
        f'def permuteRomBytes : List UInt8 := {format_bytes(rom)}',
        (ROOT / 'verification/CheckedPermuteRounds.lean.in').read_text(),
        (ROOT / 'verification/CheckedPermuteTrp.lean.in').read_text(),
        (ROOT / 'verification/CheckedPermuteChiIota.lean.in').read_text(),
        (ROOT / 'verification/CheckedPermute.lean.in').read_text(),
        'end LeanKey.CheckedPermute',
        axiom_guard(ROOTS),
    ]
    subprocess.run(['lake', 'build', *MODULES], cwd=NATIVE, check=True)
    check_snapshot('\n'.join(proof))
    if elf.read_bytes() != image:
        raise ValueError('chain.elf changed during checking')
    print(f'PASS checked_permute: {PERMUTE_SIZE} bytes at {PERMUTE_PC:#x} + {RODATA_SIZE} .rodata bytes at {RODATA_PC:#x}, '
          f'494488 steps (24 rounds), 2 ELF mutants rejected, ELF {DIGEST}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('elf', type=Path)
    replay(parser.parse_args().elf)
