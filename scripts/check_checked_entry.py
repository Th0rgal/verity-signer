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
DEC, DEC_SIZE = 0x10000, 16
FILL, FILL_SIZE = 0x19530, 42
PROLOGUE = 28
PAIR_SIZE = 38
GUARD, GUARD_SIZE = 0x1571c, 32
INIT_SIZE, MATCH_SIZE, UPDATE_SIZE = 14, 30, 28
GATHER_INIT_SIZE, GATHER_COPY_SIZE, GATHER_SELECT_SIZE = 26, 20, 22
CONTEXT, CONTEXT_SIZE = 0x157d8, 252
STAGING, STAGING_SIZE = 0x158d4, 428
PAYLOAD, PAYLOAD_SIZE = 0x15a80, 456
CLEAR_CALL, CLEAR_CALL_SIZE = 0x15c48, 12
ABSORB, ABSORB_SIZE = 0x15c54, 380
MODULES = ('LeanNative.Semantics.RV32RoleGuard', 'LeanNative.Semantics.RV32ShiftTail',
           'LeanNative.Semantics.RV32CompressedSave', 'LeanNative.Semantics.RV32BoundedPair',
           'LeanNative.Semantics.RV32MaxGuard', 'LeanNative.Semantics.RV32AffineInit',
           'LeanNative.Semantics.RV32AffineMatch', 'LeanNative.Semantics.RV32PairUpdate',
           'LeanNative.Semantics.RV32GatherLoop', 'LeanNative.Semantics.RV32Buffers',
           'LeanNative.Semantics.RV32FixedCall', 'LeanNative.Semantics.RV32FillSetup',
           'LeanNative.Semantics.RV32FillLoop', 'LeanNative.Semantics.RV32FillFinish',
           'LeanNative.Semantics.RV32CompressedRestore', 'LeanNative.Semantics.RV32LiteralStores',
           'LeanNative.Semantics.RV32ByteStream', 'LeanNative.Semantics.RV32PartialFill',
           'LeanNative.Semantics.RV32BytePath', 'LeanNative.Proofs.RV32ByteValue',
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
    dec = function_offset('lean_native_rt_dec', 'Local', DEC, DEC_SIZE)
    fill = function_offset('__wrap_memset', 'Global', FILL, FILL_SIZE)
    entry = image[start:start + SIZE]
    if entry[40:] != b'\x00\x00':
        raise ValueError('expected 42-byte checked_entry with 0000 rejection at +40')
    pair = target + PROLOGUE
    dec_call = pair + PAIR_SIZE
    fill_call = dec_call + 12
    finish = fill_call + 16
    restore = finish + 18
    fill_loop = fill + 28
    guard = target + GUARD - TARGET
    init = guard + GUARD_SIZE
    loop = init + INIT_SIZE
    update = loop + MATCH_SIZE
    gather_init = update + UPDATE_SIZE
    gather_copy = gather_init + GATHER_INIT_SIZE
    gather_select = gather_copy + GATHER_COPY_SIZE
    context = target + CONTEXT - TARGET
    if not target <= context < context + CONTEXT_SIZE <= target + TARGET_SIZE:
        raise ValueError('context outside completeCheckedF')
    staging = target + STAGING - TARGET
    if not target <= staging < staging + STAGING_SIZE <= target + TARGET_SIZE:
        raise ValueError('staging outside completeCheckedF')
    payload = target + PAYLOAD - TARGET
    if not target <= payload < payload + PAYLOAD_SIZE <= target + TARGET_SIZE:
        raise ValueError('payload outside completeCheckedF')
    clear_call = target + CLEAR_CALL - TARGET
    if not target <= clear_call < clear_call + CLEAR_CALL_SIZE <= target + TARGET_SIZE:
        raise ValueError('clear_call outside completeCheckedF')
    absorb = target + ABSORB - TARGET
    if not target <= absorb < absorb + ABSORB_SIZE <= target + TARGET_SIZE:
        raise ValueError('absorb outside completeCheckedF')
    return (entry, image[target:pair], image[pair:dec_call], image[guard:init],
            image[init:loop], image[loop:update], image[update:gather_init],
            image[gather_init:gather_copy], image[gather_copy:gather_select],
            image[gather_select:gather_select + GATHER_SELECT_SIZE],
            image[dec:dec + DEC_SIZE], image[dec_call:fill_call], image[fill_call:finish],
            image[fill:fill_loop], image[fill_loop:fill_loop + 12], image[finish:restore],
            image[restore:guard], image[context:context + CONTEXT_SIZE], image[staging:staging + STAGING_SIZE],
            image[payload:payload + PAYLOAD_SIZE], image[clear_call:clear_call + CLEAR_CALL_SIZE],
            image[absorb:absorb + ABSORB_SIZE])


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
    names = ('entry', 'prologue', 'pair', 'guard', 'init', 'loop', 'update', 'gatherInit',
             'gatherCopy', 'gatherSelect', 'decGuard', 'decCall', 'fillCall', 'fillGuard',
             'fillLoop', 'finish', 'restore', 'context', 'staging', 'payload', 'clearCall', 'absorb')
    slices = zip(names, extract(image), strict=True)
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
             source_guard('LeanKey/Fast/Signer.lean', 'LeanKey.Fast', ['contextF', 'randomizerF']),
             source_guard('Spec/Fast/Inputs.lean', 'Spec.Fast', ['context_writes', 'randomizer_input']),
             source_guard('LeanKey/Params.lean', 'LeanKey', ['FRAME', 'CONTEXT', 'keccak256']),
             source_guard('LeanKey/Fast/Work.lean', 'LeanKey.Fast', ['hashAt', 'hashWork']),
             source_guard('Spec/Fast/Work.lean', 'Spec.Fast', ['hashWork_keccak']),
             source_guard('LeanKey/Keccak.lean', 'LeanKey.Keccak', ['padBlock', 'absorbBlock', 'keccak256']),
             'namespace LeanKey.CheckedEntry',
             f'def entryPC : UInt32 := 0x{ENTRY:x}',
             f'def targetPC : UInt32 := 0x{TARGET:x}',
             *(f'def {name}Bytes : List UInt8 := [' + ', '.join(f'0x{byte:02x}' for byte in code) + ']'
               for name, code in slices),
             (ROOT / 'verification/CheckedEntry.lean.in').read_text(),
             (ROOT / 'verification/CheckedMessage.lean.in').read_text(),
             (ROOT / 'verification/CheckedReadback.lean.in').read_text(),
             (ROOT / 'verification/CheckedCapture.lean.in').read_text(),
             (ROOT / 'verification/CheckedRefusal.lean.in').read_text(),
             (ROOT / 'verification/ContextSource.lean.in').read_text(),
             (ROOT / 'verification/CheckedContext.lean.in').read_text(),
             (ROOT / 'verification/RandomizerSource.lean.in').read_text(),
             (ROOT / 'verification/CheckedStaging.lean.in').read_text(),
             (ROOT / 'verification/CheckedPayload.lean.in').read_text(),
             (ROOT / 'verification/CheckedClear.lean.in').read_text(),
             (ROOT / 'verification/AbsorbSource.lean.in').read_text(),
             (ROOT / 'verification/CheckedAbsorb.lean.in').read_text(),
             (ROOT / 'verification/CheckedLanes.lean.in').read_text(),
             (ROOT / 'verification/CheckedPermuteCall.lean.in').read_text(),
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
                          'LeanKey.CheckedEntry.captureRun', 'LeanKey.CheckedEntry.validRefusal',
                          'LeanKey.CheckedEntry.rejectRefusal', 'LeanKey.CheckedEntry.refusalPermissions',
                          'LeanKey.CheckedEntry.backedWitness', 'LeanKey.CheckedEntry.refusalRun',
                          'LeanKey.CheckedEntry.contextSource', 'LeanKey.CheckedEntry.contextFlag',
                          'LeanKey.CheckedEntry.validContext', 'LeanKey.CheckedEntry.rejectContext',
                          'LeanKey.CheckedEntry.contextRun', 'LeanKey.CheckedEntry.sealedSnapshot',
                          'LeanKey.CheckedEntry.randomizerPipeline', 'LeanKey.CheckedEntry.randomizerSource',
                          'LeanKey.CheckedEntry.randomizerKey', 'LeanKey.CheckedEntry.randomizerPublicSeed',
                          'LeanKey.CheckedEntry.randomizerContext', 'LeanKey.CheckedEntry.randomizerMessage',
                          'LeanKey.CheckedEntry.validStaging', 'LeanKey.CheckedEntry.rejectStaging',
                          'LeanKey.CheckedEntry.stagingRun', 'LeanKey.CheckedEntry.validPayload',
                          'LeanKey.CheckedEntry.rejectPayload', 'LeanKey.CheckedEntry.payloadRun',
                          'LeanKey.CheckedEntry.validClear', 'LeanKey.CheckedEntry.rejectClear',
                          'LeanKey.CheckedEntry.clearRun', 'LeanKey.CheckedEntry.padBlock128',
                          'LeanKey.CheckedEntry.randomizerPadBlock', 'LeanKey.CheckedEntry.randomizerAbsorb',
                          'LeanKey.CheckedEntry.randomizerKeccak',
                          'LeanKey.CheckedEntry.selectLane', 'LeanKey.CheckedEntry.validAbsorb',
                          'LeanKey.CheckedEntry.rejectAbsorb', 'LeanKey.CheckedEntry.absorbRun',
                          'LeanKey.CheckedEntry.validLanes', 'LeanKey.CheckedEntry.rejectLanes',
                          'LeanKey.CheckedEntry.absorbLane', 'LeanKey.CheckedEntry.permuteCallRun'])]
    subprocess.run(['lake', 'build', *MODULES], cwd=NATIVE, check=True)
    check_snapshot(proof)
    if elf.read_bytes() != image:
        raise ValueError('checked_entry ELF changed during checking')
    print(f'PASS checked_entry: {DEC_SIZE} bytes at {DEC:#x}, {SIZE} bytes at {ENTRY:#x}, '
          f'{GUARD - TARGET} bytes at {TARGET:#x}, 40 bytes at {FILL:#x}, '
          f'{GUARD_SIZE + INIT_SIZE + MATCH_SIZE + UPDATE_SIZE} bytes at {GUARD:#x}, '
          f'{GATHER_INIT_SIZE + GATHER_COPY_SIZE + GATHER_SELECT_SIZE} bytes at 0x15784, '
          f'{CONTEXT_SIZE} bytes at {CONTEXT:#x}, {STAGING_SIZE} bytes at {STAGING:#x}, '
          f'{PAYLOAD_SIZE} bytes at {PAYLOAD:#x}, {CLEAR_CALL_SIZE} bytes at {CLEAR_CALL:#x}, '
          f'{ABSORB_SIZE} bytes at {ABSORB:#x}, ELF {DIGEST}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('elf', type=Path)
    replay(parser.parse_args().elf)
