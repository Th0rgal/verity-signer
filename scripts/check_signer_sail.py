"""Replay unified C-enabled Sail RV32IMAC signer refinement against pinned chain.elf."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
DIGEST = 'd9c679a7834ed470f403f1a3d94a9a56f99af5a6af3b9f4328d28ded7b8b21ad'
ENTRY, SIZE, TARGET, TARGET_SIZE = 0x10010, 42, 0x1568e, 16034
DEC, DEC_SIZE, PERMUTE, PERMUTE_SIZE = 0x10000, 16, 0x1003a, 3720
RODATA, RODATA_SIZE, FILL, FILL_SIZE = 0x1a59c, 0xb4, 0x19530, 42
PROLOGUE, PAIR_SIZE, GUARD, GUARD_SIZE = 28, 38, 0x1571c, 32
INIT_SIZE, MATCH_SIZE, UPDATE_SIZE = 14, 30, 28
GATHER_INIT_SIZE, GATHER_COPY_SIZE, GATHER_SELECT_SIZE = 26, 20, 22
CONTEXT, CONTEXT_SIZE, STAGING, STAGING_SIZE = 0x157d8, 252, 0x158d4, 428
PAYLOAD, PAYLOAD_SIZE, CLEAR_CALL, CLEAR_CALL_SIZE = 0x15a80, 456, 0x15c48, 12
ABSORB, ABSORB_SIZE, SQUEEZE, SQUEEZE_SIZE = 0x15c54, 380, 0x15dd0, 288

MODULES = (
    'LeanNative.Semantics.RV32RoleGuard', 'LeanNative.Semantics.RV32ShiftTail',
    'LeanNative.Semantics.RV32CompressedSave', 'LeanNative.Semantics.RV32BoundedPair',
    'LeanNative.Semantics.RV32MaxGuard', 'LeanNative.Semantics.RV32AffineInit',
    'LeanNative.Semantics.RV32AffineMatch', 'LeanNative.Semantics.RV32PairUpdate',
    'LeanNative.Semantics.RV32GatherLoop', 'LeanNative.Semantics.RV32Buffers',
    'LeanNative.Semantics.RV32FixedCall', 'LeanNative.Semantics.RV32FillSetup',
    'LeanNative.Semantics.RV32FillLoop', 'LeanNative.Semantics.RV32FillFinish',
    'LeanNative.Semantics.RV32CompressedRestore', 'LeanNative.Semantics.RV32LiteralStores',
    'LeanNative.Semantics.RV32ByteStream', 'LeanNative.Semantics.RV32PartialFill',
    'LeanNative.Semantics.RV32BytePath', 'LeanNative.Semantics.RV32MappedPermissions',
    'LeanNative.Semantics.RV32SymEval', 'LeanNative.Proofs.RV32ByteValue',
    'LeanNative.Proofs.AxiomCone',
)

SAIL_ROOTS = [
    'LeanKey.CheckedEntry.sailMainClosed', 'LeanKey.CheckedEntry.sailRestoreCovered',
    'LeanKey.CheckedEntry.sailRestoreStepPC', 'LeanKey.CheckedEntry.captureDataBounds',
    'LeanKey.CheckedEntry.refusalDataBounds', 'LeanKey.CheckedEntry.permuteDataBounds',
    'LeanKey.CheckedEntry.squeezeDataBounds', 'LeanKey.CheckedEntry.checkedEntry_sail',
    'LeanKey.CheckedEntry.frameRun_sail', 'LeanKey.CheckedEntry.captureRun_sail',
    'LeanKey.CheckedEntry.refusalRun_sail', 'LeanKey.CheckedEntry.permuteCallRun_sail',
    'LeanKey.CheckedEntry.squeezeRun_sail', 'LeanKey.CheckedEntry.sailPermuteCovered',
    'LeanKey.CheckedEntry.scanProloguePCs', 'LeanKey.CheckedEntry.scanTrpInitPCs',
    'LeanKey.CheckedEntry.scanTrpPCs0', 'LeanKey.CheckedEntry.scanTrpPCs1',
    'LeanKey.CheckedEntry.scanTrpPCs2', 'LeanKey.CheckedEntry.scanTrpPCs3',
    'LeanKey.CheckedEntry.scanTrpPCs4', 'LeanKey.CheckedEntry.scanChiInitPCs',
    'LeanKey.CheckedEntry.scanChiPCs', 'LeanKey.CheckedEntry.scanIotaPCs',
    'LeanKey.CheckedEntry.scanEpiloguePCs', 'LeanKey.CheckedEntry.permuteRun_sail',
    'LeanKey.CheckedEntry.randomizerKeccakE2ERun_sail',
    'LeanKey.CheckedEntry.rejectMutatedSailCode', 'LeanKey.CheckedEntry.rejectOutOfRangeSignerPC',
    'LeanKey.CheckedEntry.rejectReadOnlySnapshotStore', 'LeanKey.CheckedEntry.rejectRxCodeStore',
]


def walk_pcs(base, data):
    pcs, idx = [], 0
    while idx < len(data):
        pcs.append(base + idx)
        half = data[idx] | (data[idx + 1] << 8)
        idx += 4 if (half & 3) == 3 else 2
    if idx != len(data):
        raise ValueError(f'unaligned instruction stream at {base:#x}')
    return pcs


def chunk_region(text_off, text_addr, image, start, end, step=64):
    rows, cur = [], start
    while cur < end:
        sz = min(step, end - cur)
        off = text_off + cur - text_addr
        rows.append((cur, sz, image[off:off + sz]))
        cur += sz
    return rows


def extract(image, load_table):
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
    rodata, = [row['Section'] for row in report['Sections'] if row['Section']['Name']['Name'] == '.rodata']
    if (rodata['Type']['Name'] != 'SHT_PROGBITS' or rodata['Flags']['Value'] != 2
            or (rodata['Address'], rodata['Size']) != (RODATA, RODATA_SIZE)):
        raise ValueError('unexpected .rodata placement')
    rom_off, rom_end = rodata['Offset'], RODATA + RODATA_SIZE
    if not any(flags in (4, 5) and addr <= RODATA < rom_end <= addr + length and rom_off == off + RODATA - addr
               for off, addr, length, flags in loads):
        raise ValueError('.rodata is not file-backed in read-only segment')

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
    perm_off = function_offset('l_LeanKey_Fast_permute', 'Local', PERMUTE, PERMUTE_SIZE)
    fill = function_offset('__wrap_memset', 'Global', FILL, FILL_SIZE)
    perm_code, perm_rom = image[perm_off:perm_off + PERMUTE_SIZE], image[rom_off:rom_off + RODATA_SIZE]
    if perm_code[-2:] != b'\x00\x00':
        raise ValueError('expected 0x0000 trap at end of l_LeanKey_Fast_permute')
    perm_pcs = walk_pcs(PERMUTE, perm_code[:-2])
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
    staging = target + STAGING - TARGET
    payload = target + PAYLOAD - TARGET
    clear_call = target + CLEAR_CALL - TARGET
    absorb = target + ABSORB - TARGET
    squeeze = target + SQUEEZE - TARGET

    named = (
        ('entry', entry), ('prologue', image[target:pair]), ('pair', image[pair:dec_call]),
        ('guard', image[guard:init]), ('init', image[init:loop]), ('loop', image[loop:update]),
        ('update', image[update:gather_init]), ('gatherInit', image[gather_init:gather_copy]),
        ('gatherCopy', image[gather_copy:gather_select]),
        ('gatherSelect', image[gather_select:gather_select + GATHER_SELECT_SIZE]),
        ('decGuard', image[dec:dec + DEC_SIZE]), ('decCall', image[dec_call:fill_call]),
        ('fillCall', image[fill_call:finish]), ('fillGuard', image[fill:fill_loop]),
        ('fillLoop', image[fill_loop:fill_loop + 12]), ('finish', image[finish:restore]),
        ('restore', image[restore:guard]), ('context', image[context:context + CONTEXT_SIZE]),
        ('staging', image[staging:staging + STAGING_SIZE]),
        ('payload', image[payload:payload + PAYLOAD_SIZE]),
        ('clearCall', image[clear_call:clear_call + CLEAR_CALL_SIZE]),
        ('absorb', image[absorb:absorb + ABSORB_SIZE]),
        ('squeeze', image[squeeze:squeeze + SQUEEZE_SIZE]),
    )

    t_off, t_addr = text['Offset'], text['Address']
    main_slices = (
        [(DEC, DEC_SIZE, image[dec:dec + DEC_SIZE]),
         (ENTRY, SIZE, entry),
         (FILL, 40, image[fill:fill + 40])]
        + chunk_region(t_off, t_addr, image, TARGET, 0x156fe, 64)
        + chunk_region(t_off, t_addr, image, GUARD, SQUEEZE + SQUEEZE_SIZE, 64)
    )
    main_pcs = (
        walk_pcs(ENTRY, entry[:40])
        + walk_pcs(TARGET, image[target:restore])
        + walk_pcs(GUARD, image[guard:squeeze + SQUEEZE_SIZE])
    )
    callee_pcs = walk_pcs(DEC, image[dec:dec + 14]) + walk_pcs(FILL, image[fill:fill + 40])
    exit_pcs = [0x1000e, 0x10038, 0x1003a, 0x156fe, 0x15ef0, 0x19526, 0x1952e, 0x19558]
    return named, main_slices, main_pcs, callee_pcs, exit_pcs, perm_code, perm_rom, perm_pcs


def signer_sources():
    paths = [ROOT / name for name in ('lakefile.lean', 'lean-toolchain', 'lake-manifest.json', 'Spec.lean')]
    for package in ('LeanKey', 'Spec'):
        paths.extend((ROOT / package).rglob('*.lean'))
    return {path.relative_to(ROOT): path.read_bytes() for path in paths}


def fmt_bytes(data):
    return '[' + ', '.join(f'0x{b:02x}' for b in data) + ']'


def audit_block(roots):
    listed = ', '.join(f'``{name}' for name in roots)
    return f'''open Lean Elab Command in
run_cmd do
  let roots : List Name := [{listed}]
  for root in roots do
    let deps ← liftCoreM <| Lean.collectAxioms root
    for dep in deps do
      unless [``propext, ``Quot.sound].contains dep do
        throwError "unexpected axiom {{dep}} in {{root}}"
    logInfo m!"{{root}}: {{deps}}"
  let violations := LeanNative.Proofs.auditExecutableCone (← getEnv) roots
  unless violations.isEmpty do
    throwError "unexpected dependencies: {{LeanNative.Proofs.renderConeViolations violations}}"
  let patched := [``LeanRV32D.Functions.legalize_trigger_privilege_modes, ``LeanRV32D.Functions.match_mcontrol6]
  let reached := LeanNative.Proofs.coneViolations (← getEnv) (fun info =>
    if patched.any (·.isPrefixOf info.name) then some "patched trigger" else none) 1000000 roots {{}} []
  unless reached.isEmpty do
    throwError "signer trigger dependency: {{LeanNative.Proofs.renderConeViolations reached}}"
  logInfo "WS1C signer Sail audit passed: 0 unexpected axioms, 0 cone violations, 0 trigger violations."'''


def replay(elf):
    sail_path = os.environ.get('RV32_SAIL_PATH')
    if not sail_path:
        raise SystemExit(
            'Run via: bash ../lean-native/scripts/check_rv32_sail_unified.sh MODEL -- '
            'python3 -B scripts/check_signer_sail.py ../wave1-contracts/chain.elf'
        )
    native_root = Path(sail_path.split(os.pathsep)[-1]).parents[3]
    sys.path.insert(0, str(native_root / 'scripts'))
    from check_rv32_scalar import load_table, source_guard

    for rel in ('verification/SignerSailBase.lean.in', 'verification/SignerSail.lean.in',
                'verification/SignerSailPermuteCov.lean.in', 'verification/SignerSailKeccak.lean.in'):
        p = ROOT / rel
        loc = len(p.read_text().splitlines())
        if loc > 350:
            raise ValueError(f'{p} exceeds 350 LOC ({loc})')

    image = elf.read_bytes()
    named, main_slices, main_pcs, callee_pcs, exit_pcs, perm_code, perm_rom, perm_pcs = extract(image, load_table)

    subprocess.run(['lake', 'build', *MODULES], cwd=native_root, check=True)

    slice_defs = ['def sailMainSlices : List LeanNative.RV32Sail.SignerSail.CodeSlice := [']
    for idx, (pc, sz, data) in enumerate(main_slices):
        comma = ',' if idx + 1 < len(main_slices) else ''
        slice_defs.append(f'  ⟨0x{pc:x}, {sz}, {fmt_bytes(data)}⟩{comma}')
    slice_defs.append(']')
    slice_defs.append('def sailMainPCs : List UInt32 := [' + ', '.join(f'0x{p:x}' for p in main_pcs) + ']')
    slice_defs.append('def sailCalleePCs : List UInt32 := [' + ', '.join(f'0x{p:x}' for p in callee_pcs) + ']')
    slice_defs.append('def sailExitPCs : List UInt32 := [' + ', '.join(f'0x{p:x}' for p in exit_pcs) + ']')
    slice_defs.append('def sailPermutePCs : List UInt32 := [' + ', '.join(f'0x{p:x}' for p in perm_pcs) + ']')

    perm_proof = '\n'.join([
        'import LeanNative.Semantics.RV32MappedPermissions\nimport LeanNative.Semantics.RV32SymEval',
        'import LeanNative.Proofs.AxiomCone\nimport Spec.Fast.Permute\nimport PermuteSpecAnf',
        source_guard('LeanKey/Fast/Permute.lean', 'LeanKey.Fast',
                     ['rotF', 'rhoF', 'rcF', 'piDst', 'col', 'theta', 'trp', 'chiF', 'roundsF', 'permute']),
        source_guard('Spec/Fast/Permute.lean', 'Spec.Fast', ['view', 'permute_view']),
        source_guard('LeanKey/Keccak.lean', 'LeanKey.Keccak', ['keccakF1600']),
        f'namespace LeanKey.CheckedPermute\ndef permuteCodeBytes : List UInt8 := {fmt_bytes(perm_code)}',
        f'def permuteRomBytes : List UInt8 := {fmt_bytes(perm_rom)}',
        *((ROOT / f'verification/{p}.lean.in').read_text()
          for p in ('CheckedPermuteRounds', 'CheckedPermuteTrp', 'CheckedPermuteChiIota', 'CheckedPermute')),
        'end LeanKey.CheckedPermute',
    ])
    entry_proof = '\n'.join([
        *(f'import {module}' for module in MODULES),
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
        source_guard('LeanKey/Fast/Signer.lean', 'LeanKey.Fast', ['contextF', 'randomizerF', 'selectF']),
        source_guard('Spec/Fast/Inputs.lean', 'Spec.Fast', ['context_writes', 'randomizer_input']),
        source_guard('LeanKey/Params.lean', 'LeanKey', ['FRAME', 'CONTEXT', 'keccak256', 'N']),
        source_guard('LeanKey/Fast/Work.lean', 'LeanKey.Fast', ['hashAt', 'hashWork']),
        source_guard('Spec/Fast/Work.lean', 'Spec.Fast', ['hashWork_keccak']),
        source_guard('LeanKey/Fast/Sponge.lean', 'LeanKey.Fast', ['squeezeF', 'sponge']),
        source_guard('Spec/Fast/Sponge.lean', 'Spec.Fast', ['squeezeF_spec', 'sponge_keccak256']),
        source_guard('LeanKey/Keccak.lean', 'LeanKey.Keccak',
                     ['keccakF1600', 'padBlock', 'absorbBlock', 'keccak256', 'digestBytes', 'rateBytes']),
        'namespace LeanKey.CheckedEntry',
        f'def entryPC : UInt32 := 0x{ENTRY:x}',
        f'def targetPC : UInt32 := 0x{TARGET:x}',
        f'def squeezePC : UInt32 := 0x{SQUEEZE:x}',
        *(f'def {name}Bytes : List UInt8 := {fmt_bytes(data)}' for name, data in named),
        *((ROOT / f'verification/{part}.lean.in').read_text() for part in (
            'CheckedEntry', 'CheckedMessage', 'CheckedReadback', 'CheckedCapture', 'CheckedRefusal',
            'ContextSource', 'CheckedContext', 'RandomizerSource', 'CheckedStaging', 'CheckedPayload',
            'CheckedClear', 'AbsorbSource', 'CheckedAbsorb', 'CheckedLanes', 'CheckedPermuteCall',
            'SqueezeSource', 'CheckedSqueeze')),
        'end LeanKey.CheckedEntry',
    ])
    sail_proof = '\n'.join([
        'import LeanNative.Semantics.RV32MappedPermissions\nimport LeanNative.Proofs.AxiomCone',
        'import CheckedEntrySqueezeModule\nimport CheckedPermuteModule\nimport SignerWindow\nimport MixedCertificate',
        'set_option autoImplicit false\nnamespace LeanKey.CheckedEntry',
        *slice_defs,
        *((ROOT / f'verification/{part}.lean.in').read_text() for part in (
            'CheckedRandomizerKeccak', 'SignerSailBase', 'SignerSail',
            'SignerSailPermuteCov', 'SignerSailKeccak')),
        'end LeanKey.CheckedEntry',
    ])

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
        run_env = dict(os.environ)
        run_env['LEAN_PATH'] = os.pathsep.join([str(mod_dir), str(directory / '.lake/build/lib/lean'), sail_path])
        lean_cmd = ['lean', '-j1', '-DwarningAsError=true']
        subprocess.run([*lean_cmd, '-o', str(mod_dir / 'PermuteSpecAnf.olean'),
                        str(ROOT / 'verification/PermuteSpecAnf.lean')], cwd=ROOT, env=run_env, check=True)
        procs = []
        for mod_name, mod_src in (('CheckedPermuteModule', perm_proof), ('CheckedEntrySqueezeModule', entry_proof)):
            src_path = mod_dir / f'{mod_name}.lean'
            src_path.write_text(mod_src)
            procs.append(subprocess.Popen([*lean_cmd, '-o', str(mod_dir / f'{mod_name}.olean'), str(src_path)],
                                          cwd=mod_dir, env=run_env))
        if any(proc.wait() != 0 for proc in procs):
            raise subprocess.CalledProcessError(1, lean_cmd)
        (mod_dir / 'SailProofModule.lean').write_text(sail_proof)
        subprocess.run([*lean_cmd, '-o', str(mod_dir / 'SailProofModule.olean'), str(mod_dir / 'SailProofModule.lean')],
                       cwd=mod_dir, env=run_env, check=True)
        subprocess.run([*lean_cmd, '--stdin'], cwd=mod_dir,
                       input='import SailProofModule\n' + audit_block(SAIL_ROOTS), text=True, check=True, env=run_env)
        if signer_sources() != sources:
            raise ValueError('signer sources changed during checking')

    if elf.read_bytes() != image:
        raise ValueError('checked_entry ELF changed during checking')
    print(f'PASS signer_sail: {len(main_pcs)} main PCs, {len(callee_pcs)} callee PCs, '
          f'15 restore PCs, {len(perm_pcs)} permute PCs, {len(SAIL_ROOTS)} audited roots, ELF {DIGEST}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('elf', type=Path)
    replay(parser.parse_args().elf)
