"""Replay checked_entry from the combined ELF pinned by checked_provision.sh."""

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
ENTRY, SIZE = 0x10010, 42
TARGET, TARGET_SIZE = 0x1568e, 16034
PROLOGUE = 28
PAIR_SIZE = 38
GUARD, GUARD_SIZE = 0x1571c, 32
INIT_SIZE, MATCH_SIZE, UPDATE_SIZE = 14, 30, 28
GATHER_INIT_SIZE, GATHER_COPY_SIZE, GATHER_SELECT_SIZE = 26, 20, 22
MODULES = ('LeanNative.Semantics.RV32RoleGuard', 'LeanNative.Semantics.RV32ShiftTail',
           'LeanNative.Semantics.RV32CompressedSave', 'LeanNative.Semantics.RV32BoundedPair',
           'LeanNative.Semantics.RV32MaxGuard', 'LeanNative.Semantics.RV32AffineInit',
           'LeanNative.Semantics.RV32AffineMatch', 'LeanNative.Semantics.RV32PairUpdate',
           'LeanNative.Semantics.RV32GatherLoop', 'LeanNative.Semantics.RV32Buffers',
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

    start = function_offset('checked_entry', 'Global', ENTRY, SIZE)
    target = function_offset('l_LeanKey_Fast_completeCheckedF', 'Local', TARGET, TARGET_SIZE)
    entry = image[start:start + SIZE]
    if entry[40:] != b'\x00\x00':
        raise ValueError('expected 42-byte checked_entry with 0000 rejection at +40')
    pair = target + PROLOGUE
    guard = target + GUARD - TARGET
    init = guard + GUARD_SIZE
    loop = init + INIT_SIZE
    update = loop + MATCH_SIZE
    gather_init = update + UPDATE_SIZE
    gather_copy = gather_init + GATHER_INIT_SIZE
    gather_select = gather_copy + GATHER_COPY_SIZE
    return (entry, image[target:pair], image[pair:pair + PAIR_SIZE], image[guard:init],
            image[init:loop], image[loop:update], image[update:gather_init],
            image[gather_init:gather_copy], image[gather_copy:gather_select],
            image[gather_select:gather_select + GATHER_SELECT_SIZE])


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
    entry, prologue, pair, guard, init, loop, update, gather_init, gather_copy, gather_select = extract(image)
    proof = [*(f'import {module}' for module in MODULES),
             'import Spec.Fast.CheckedCleanup',
             source_guard('LeanKey/Fast/Journal.lean', 'LeanKey.Fast.Journal',
                          ['standardLimit', 'coherent', 'recover', 'propose', 'target', 'acknowledge']),
             source_guard('LeanKey/Fast/Demo.lean', 'LeanKey.Fast', ['demoTicket', 'matchesDemo']),
             source_guard('LeanKey/Fast/Device.lean', 'LeanKey.Fast', ['prepareDemo']),
             source_guard('LeanKey/Fast/Verify.lean', 'LeanKey.Fast', ['capturePublic', 'captureLoop']),
             source_guard('Spec/Fast/Verify.lean', 'Spec.Fast',
                          ['publicOffset', 'publicSnapshot', 'capturePublic_exact']),
             source_guard('LeanKey/Fast/CheckedProvision.lean', 'LeanKey.Fast', ['completeCheckedF']),
             source_guard('Spec/Fast/Dispatch.lean', 'Spec.Fast.Journal', ['enters']),
             'namespace LeanKey.CheckedEntry',
             f'def entryPC : UInt32 := 0x{ENTRY:x}',
             f'def targetPC : UInt32 := 0x{TARGET:x}',
             'def entryBytes : List UInt8 := [' + ', '.join(f'0x{byte:02x}' for byte in entry) + ']',
             'def prologueBytes : List UInt8 := [' + ', '.join(f'0x{byte:02x}' for byte in prologue) + ']',
             'def pairBytes : List UInt8 := [' + ', '.join(f'0x{byte:02x}' for byte in pair) + ']',
             'def guardBytes : List UInt8 := [' + ', '.join(f'0x{byte:02x}' for byte in guard) + ']',
             'def initBytes : List UInt8 := [' + ', '.join(f'0x{byte:02x}' for byte in init) + ']',
             'def loopBytes : List UInt8 := [' + ', '.join(f'0x{byte:02x}' for byte in loop) + ']',
             'def updateBytes : List UInt8 := [' + ', '.join(f'0x{byte:02x}' for byte in update) + ']',
             'def gatherInitBytes : List UInt8 := [' + ', '.join(f'0x{byte:02x}' for byte in gather_init) + ']',
             'def gatherCopyBytes : List UInt8 := [' + ', '.join(f'0x{byte:02x}' for byte in gather_copy) + ']',
             'def gatherSelectBytes : List UInt8 := [' + ', '.join(f'0x{byte:02x}' for byte in gather_select) + ']',
             (ROOT / 'verification/CheckedEntry.lean.in').read_text(),
             (ROOT / 'verification/CheckedMessage.lean.in').read_text(),
             (ROOT / 'verification/CheckedReadback.lean.in').read_text(),
             (ROOT / 'verification/CheckedCapture.lean.in').read_text(),
             'end LeanKey.CheckedEntry',
             axiom_guard(['LeanKey.CheckedEntry.validEntry', 'LeanKey.CheckedEntry.checkedRun',
                          'LeanKey.CheckedEntry.entryLoaded', 'LeanKey.CheckedEntry.rejectMutant',
                          'LeanKey.CheckedEntry.validFrame', 'LeanKey.CheckedEntry.frameRun',
                          'LeanKey.CheckedEntry.frameWitness', 'LeanKey.CheckedEntry.rejectFrame',
                          'LeanKey.CheckedEntry.validJournal', 'LeanKey.CheckedEntry.journalRun',
                          'LeanKey.CheckedEntry.rejectJournal', 'LeanKey.CheckedEntry.journalRefusal',
                          'LeanKey.CheckedEntry.validGuard', 'LeanKey.CheckedEntry.guardRun',
                          'LeanKey.CheckedEntry.rejectGuard', 'LeanKey.CheckedEntry.guardTicket',
                          'LeanKey.CheckedEntry.admissionResult', 'LeanKey.CheckedEntry.validMessage',
                          'LeanKey.CheckedEntry.ticketRange', 'LeanKey.CheckedEntry.messageRun',
                          'LeanKey.CheckedEntry.rejectMessage', 'LeanKey.CheckedEntry.validUpdate',
                          'LeanKey.CheckedEntry.rejectUpdate', 'LeanKey.CheckedEntry.updateExact',
                          'LeanKey.CheckedEntry.readbackRun', 'LeanKey.CheckedEntry.enteredBudget',
                          'LeanKey.CheckedEntry.validGatherInit', 'LeanKey.CheckedEntry.validGatherCopy',
                          'LeanKey.CheckedEntry.validGatherSelect', 'LeanKey.CheckedEntry.capturePermissions',
                          'LeanKey.CheckedEntry.captureRun'])]
    subprocess.run(['lake', 'build', *MODULES], cwd=NATIVE, check=True)
    check_snapshot(proof)
    if elf.read_bytes() != image:
        raise ValueError('checked_entry ELF changed during checking')
    print(f'PASS checked_entry: {SIZE} bytes at {ENTRY:#x}, {PROLOGUE + PAIR_SIZE} bytes at {TARGET:#x}, '
          f'{GUARD_SIZE + INIT_SIZE + MATCH_SIZE + UPDATE_SIZE} bytes at {GUARD:#x}, '
          f'{GATHER_INIT_SIZE + GATHER_COPY_SIZE + GATHER_SELECT_SIZE} bytes at 0x15784, ELF {DIGEST}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('elf', type=Path)
    replay(parser.parse_args().elf)
