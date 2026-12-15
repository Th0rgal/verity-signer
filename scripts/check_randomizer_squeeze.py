"""Extract and replay the post-permutation 18-byte randomizer squeeze from chain.elf."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile

from check_arena_runtime import NATIVE, ROOT, axiom_guard
from check_rv32_scalar import load_table, source_guard


DIGEST = 'd9c679a7834ed470f403f1a3d94a9a56f99af5a6af3b9f4328d28ded7b8b21ad'
ENTRY, ENTRY_SIZE = 0x10010, 42
TARGET, TARGET_SIZE = 0x1568e, 16034
PERMUTE, PERMUTE_SIZE = 0x1003a, 3720
SQUEEZE, SQUEEZE_SIZE = 0x15dd0, 288
MODULES = ('LeanNative.Semantics.RV32Buffers',
           'LeanNative.Semantics.RV32BytePath',
           'LeanNative.Proofs.AxiomCone')


def extract(image):
    if sha256(image).hexdigest() != DIGEST:
        raise ValueError('unexpected checked_entry ELF hash')
    loads = load_table(image, byte_loader=False)
    report, = json.loads(subprocess.check_output([
        'llvm-readobj-18', '--elf-output-style=JSON', '--file-headers', '--sections', '--symbols', '-'],
        input=image))
    header = report['ElfHeader']
    if (report['FileSummary']['Format'] != 'elf32-littleriscv' or header['Entry'] != ENTRY
            or header['Type'] != 'Executable (0x2)' or header['Flags']['Value'] != 1):
        raise ValueError('expected RV32IMAC checked_entry executable')
    text, = [row['Section'] for row in report['Sections'] if row['Section']['Name']['Name'] == '.text']
    if text['Type']['Name'] != 'SHT_PROGBITS' or text['Flags']['Value'] != 6:
        raise ValueError('expected executable .text')

    def function_offset(name, binding, pc, size):
        symbol, = [row['Symbol'] for row in report['Symbols'] if row['Symbol']['Name']['Name'] == name]
        end = pc + size
        if (symbol['Section']['Value'] != text['Index'] or symbol['Type']['Name'] != 'Function'
                or symbol['Binding']['Name'] != binding or symbol['Other']['Value'] != 0
                or (symbol['Value'], symbol['Size']) != (pc, size)
                or not text['Address'] <= pc < end <= text['Address'] + text['Size']):
            raise ValueError(f'unexpected {name} placement')
        start = text['Offset'] + pc - text['Address']
        if not any(flags == 5 and address <= pc < end <= address + length and start == offset + pc - address
                   for offset, address, length, flags in loads):
            raise ValueError(f'{name} is not file-backed in the executable segment')
        return start

    function_offset('checked_entry', 'Global', ENTRY, ENTRY_SIZE)
    function_offset('l_LeanKey_Fast_permute', 'Local', PERMUTE, PERMUTE_SIZE)
    target = function_offset('l_LeanKey_Fast_completeCheckedF', 'Local', TARGET, TARGET_SIZE)
    squeeze = target + SQUEEZE - TARGET
    if not target <= squeeze < squeeze + SQUEEZE_SIZE <= target + TARGET_SIZE:
        raise ValueError('squeeze slice outside completeCheckedF')
    return image[squeeze:squeeze + SQUEEZE_SIZE]


def signer_sources():
    paths = [ROOT / name for name in ('lakefile.lean', 'lean-toolchain', 'lake-manifest.json', 'Spec.lean')]
    for package in ('LeanKey', 'Spec'):
        paths.extend((ROOT / package).rglob('*.lean'))
    return {path.relative_to(ROOT): path.read_bytes() for path in paths}


def check_snapshot(proof):
    sources = signer_sources()
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp)
        for path, content in sources.items():
            target = directory / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(content)
        env = dict(os.environ, LEAN_PATH='', LEAN_SRC_PATH='')
        subprocess.run(['lake', 'build', 'Spec.Fast.CheckedCleanup'], cwd=directory, env=env, check=True)
        env['LEAN_PATH'] = str(directory / '.lake/build/lib/lean')
        subprocess.run(['lake', 'env', 'lean', '-j1', '-DwarningAsError=true', '--stdin'], cwd=NATIVE,
                       input='\n'.join(proof), text=True, check=True, env=env)
        if signer_sources() != sources:
            raise ValueError('signer sources changed during checking')


def replay(elf):
    image = elf.read_bytes()
    squeeze_bytes = extract(image)
    proof = [*(f'import {module}' for module in MODULES),
             'import Spec.Fast.CheckedCleanup',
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
             f'def squeezePC : UInt32 := 0x{SQUEEZE:x}',
             'def squeezeBytes : List UInt8 := [' + ', '.join(f'0x{byte:02x}' for byte in squeeze_bytes) + ']',
             (ROOT / 'verification/RandomizerSource.lean.in').read_text(),
             (ROOT / 'verification/AbsorbSource.lean.in').read_text(),
             (ROOT / 'verification/SqueezeSource.lean.in').read_text(),
             (ROOT / 'verification/CheckedSqueeze.lean.in').read_text(),
             'end LeanKey.CheckedEntry',
             axiom_guard([
                 'LeanKey.CheckedEntry.squeezeLaneByte',
                 'LeanKey.CheckedEntry.squeezeDigest18',
                 'LeanKey.CheckedEntry.bufLaneByte',
                 'LeanKey.CheckedEntry.squeezeBuf18',
                 'LeanKey.CheckedEntry.randomizerSqueezedBytes',
                 'LeanKey.CheckedEntry.randomizerPermutedMatches',
                 'LeanKey.CheckedEntry.randomizerAcceptedOutput',
                 'LeanKey.CheckedEntry.validSqueeze',
                 'LeanKey.CheckedEntry.rejectSqueeze',
                 'LeanKey.CheckedEntry.squeezeRun',
                 'LeanKey.CheckedEntry.squeezeRandomizerRun',
             ])]
    subprocess.run(['lake', 'build', *MODULES], cwd=NATIVE, check=True)
    check_snapshot(proof)
    if elf.read_bytes() != image:
        raise ValueError('checked_entry ELF changed during checking')
    print(f'PASS randomizer_squeeze: {SQUEEZE_SIZE} bytes at {SQUEEZE:#x}, ELF {DIGEST}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('elf', type=Path)
    replay(parser.parse_args().elf)
