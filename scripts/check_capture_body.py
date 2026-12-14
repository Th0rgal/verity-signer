"""Replay the straight-line gather inside the pinned offline capturePublic ELF."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile

from check_arena_runtime import NATIVE, ROOT, axiom_guard
from check_rv32_scalar import TOOLCHAIN, load_table, source_guard


DIGEST = '6e3ea5a62cc279b0224661e0aaed6d9700c72dbfe9d0ec1474bd1dbda74bf4aa'
SYMBOL = 'l_LeanKey_Fast_capturePublic'
ENTRY, SIZE = 0x10bde, 630
PC, LENGTH = 0x10c0e, 576


def extract(image):
    load_table(image, byte_loader=False)
    if sha256(image).hexdigest() != DIGEST:
        raise ValueError('unexpected capturePublic ELF hash')
    report, = json.loads(subprocess.check_output([
        'llvm-readobj-18', '--elf-output-style=JSON', '--file-headers', '--sections',
        '--program-headers', '--symbols', '-'], input=image))
    header = report['ElfHeader']
    if (report['FileSummary']['Format'] != 'elf32-littleriscv' or header['Entry'] != ENTRY
            or header['Type'] != 'Executable (0x2)' or header['Flags']['Value'] != 1):
        raise ValueError('expected RV32IMAC capturePublic executable')
    text, = [row['Section'] for row in report['Sections'] if row['Section']['Name']['Name'] == '.text']
    symbol, = [row['Symbol'] for row in report['Symbols'] if row['Symbol']['Name']['Name'] == SYMBOL]
    if (text['Type']['Name'] != 'SHT_PROGBITS' or text['Flags']['Value'] != 6
            or symbol['Section']['Value'] != text['Index'] or symbol['Type']['Name'] != 'Function'
            or symbol['Binding']['Name'] != 'Global' or symbol['Other']['Value'] != 0
            or (symbol['Value'], symbol['Size']) != (ENTRY, SIZE)
            or not text['Address'] <= ENTRY < ENTRY + SIZE <= text['Address'] + text['Size']
            or PC != ENTRY + 48 or PC + LENGTH != ENTRY + SIZE - 6):
        raise ValueError('unexpected capturePublic placement')
    segments = (row['ProgramHeader'] for row in report['ProgramHeaders'])
    segment, = [seg for seg in segments if seg['Type']['Name'] == 'PT_LOAD'
                and seg['VirtualAddress'] <= ENTRY < seg['VirtualAddress'] + seg['MemSize']]
    start = text['Offset'] + PC - text['Address']
    if (segment['Flags']['Value'] != 5 or ENTRY + SIZE > segment['VirtualAddress'] + segment['FileSize']
            or start != segment['Offset'] + PC - segment['VirtualAddress'] or start + LENGTH > len(image)):
        raise ValueError('capturePublic is not file-backed in the executable segment')
    return image[start:start + LENGTH]


def check_snapshot(directory, proof):
    subprocess.run(['lake', 'build', 'LeanNative.Proofs.RV32GatherDenied', 'LeanNative.Proofs.AxiomCone'],
                   cwd=NATIVE, check=True)
    subprocess.run(['lake', 'build', 'Spec.Fast.Verify'], cwd=ROOT, check=True)
    library = ROOT / '.lake/build/lib/lean'
    sources = [Path(package) / 'Fast/Verify.lean' for package in ('LeanKey', 'Spec')]
    snapshot = {source: (ROOT / source).read_bytes() for source in sources}
    for package in ('LeanKey', 'Spec'):
        for module in (library / package).rglob('*.olean'):
            relative = module.relative_to(library)
            if relative.with_suffix('.lean') not in snapshot:
                target = directory / relative
                target.parent.mkdir(parents=True, exist_ok=True)
                target.symlink_to(module)
    paths = [directory, NATIVE / '.lake/build/lib/lean', NATIVE / '.lake/packages/lean-sys/.lake/build/lib/lean']
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)), LEAN_SRC_PATH=str(ROOT),
               ELAN_TOOLCHAIN=TOOLCHAIN)
    lean = ['lean', '-j1', '-DwarningAsError=true']
    for source in sources:
        subprocess.run([*lean, '-o', directory / source.with_suffix('.olean'), source],
                       cwd=ROOT, env=env, check=True)
    subprocess.run([*lean, '--stdin'], cwd=ROOT, env=env, input='\n'.join(proof), text=True, check=True)
    if any((ROOT / path).read_bytes() != data for path, data in snapshot.items()):
        raise ValueError('capturePublic source changed during checking')


def replay(elf):
    image = elf.read_bytes()
    body = extract(image)
    spec = 'Spec/Fast/Verify.lean'
    proof = ['import Spec.Fast.Verify', 'import LeanNative.Proofs.RV32GatherDenied',
             'import LeanNative.Proofs.AxiomCone',
             source_guard(spec, 'Spec.Fast', ['publicOffset', 'publicSnapshot', 'capturePublic_exact']),
             source_guard('LeanKey/Fast/Verify.lean', 'LeanKey.Fast', ['capturePublic', 'captureLoop']),
             'namespace LeanKey.CheckedCapture',
             f'def bodyPC : UInt32 := 0x{PC:x}',
             'def bodyBytes : List UInt8 := [' + ', '.join(f'0x{byte:02x}' for byte in body) + ']',
             (ROOT / 'verification/CaptureBody.lean.in').read_text(),
             'end LeanKey.CheckedCapture',
             axiom_guard(['LeanKey.CheckedCapture.checkedBody', 'LeanKey.CheckedCapture.rejectMutant',
                          'LeanKey.CheckedCapture.captureBody', 'LeanKey.CheckedCapture.captureWitness',
                          'LeanKey.CheckedCapture.captureDenied', 'LeanKey.CheckedCapture.deniedWitness',
                          'Spec.Fast.capturePublic_exact'])]
    with tempfile.TemporaryDirectory() as directory:
        check_snapshot(Path(directory), proof)
    if elf.read_bytes() != image:
        raise ValueError('capturePublic ELF changed during checking')
    print(f'PASS capturePublic body: {LENGTH} bytes at {PC:#x}, ELF {DIGEST}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('elf', type=Path)
    replay(parser.parse_args().elf)
