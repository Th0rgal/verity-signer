"""Bind acknowledgement, snapshots, refusal wipe, and finish message/ticket admission to the linked RAM fixture."""

import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from validate_rv32_target import DEFAULT, ROOT, extract, extract_readonly

PREFIX_MODULES = ['RV32AddressFrame', 'RV32AddressSetup', 'RV32CopyBlock',
                  'RV32AddressFields', 'RV32PutWord', 'RV32DomainStore',
                  'RV32SeedBlock', 'RV32ShakeEntry', 'RV32SpongeFrame', 'RV32SpongeSetup',
                  'RV32BoxSeries', 'RV32Memset', 'RV32AbsorbCall',
                  'RV32XorFrame', 'RV32XorSetup', 'RV32XorIndex', 'RV32LaneLoad',
                  'RV32LaneAdvance', 'RV32LaneSweep', 'RV32InputGate', 'RV32RegionRead',
                  'RV32SecondGate', 'RV32ThirdGate', 'RV32FourthGate', 'RV32FifthGate',
                  'RV32SixthGate', 'RV32SixthLoad', 'RV32SeventhGate',
                  'RV32SeventhLoad', 'RV32EighthGate', 'RV32EighthLoad', 'RV32PadHead',
                  'RV32PackBlock', 'RV32LaneXor', 'RV32LaneWrite', 'RV32WriteCode', 'RV32WriteShifts',
                  'RV32LoopGate', 'RV32LoopSetup', 'RV32LoopReadStart', 'RV32LoopByte',
                  'RV32LoopReadGate', 'RV32LoopZero', 'RV32LoopXor',
                  'RV32LoopInFirst', 'RV32LoopInMiddle', 'RV32LoopInLast', 'RV32LoopPack', 'RV32LoopBack',
                  'RV32LoopStores', 'RV32LoopReturn', 'RV32RoundsCall', 'RV32RoundsFrame',
                  'RV32RoundsSetup', 'RV32RoundsGate', 'RV32RoundsRead', 'RV32RoundsPack',
                  'RV32PackedWord', 'RV32RoundsWord', 'RV32RoundsByte', 'RV32RoundsTailRead',
                  'RV32ThetaBlock', 'RV32ThetaFinish', 'RV32ThetaXor', 'RV32ThetaStores', 'RV32RhoStart',
                  'RV32RhoSwitch', 'RV32RhoCases', 'RV32RhoDefault', 'RV32RhoTable', 'RV32RhoByte',
                  'RV32RhoAdjust', 'RV32RhoFetch', 'RV32RhoLayout', 'RV32PiIndex', 'RV32PiGate',
                  'RV32PiBlock', 'RV32PiSelect', 'RV32PiRotate', 'RV32PiStores', 'RV32PiBack',
                  'RV32ReadSlice', 'RV32ChiHead', 'RV32ChiHeadStoreCode', 'RV32ChiIndex',
                  'RV32ChiLow', 'RV32ChiHigh', 'RV32ChiCurrentCode', 'RV32ChiLeft',
                  'RV32ChiRight', 'RV32ChiTailCode', 'RV32IotaLoad', 'RV32IotaSwitch',
                  'RV32IotaTable', 'RV32IotaCases', 'RV32IotaDefault', 'RV32IotaStoreCode',
                  'RV32RoundsReturn', 'RV32SqueezeSetup', 'RV32SqueezeRead', 'RV32SqueezeLast',
                  'RV32SqueezePack', 'RV32SqueezeTail', 'RV32SpongeReturn', 'RV32LeavesCall',
                  'RV32LeavesFrame', 'RV32LeavesSetup']

ROUND_RANGES = [(0x6006244e, 0x6006248a, 'roundsFrame'),
                (0x6006248e, 0x600624e4, 'roundsSetup'),
                (0x6006258e, 0x600625a0, 'roundsGate'),
                (0x600625a4, 0x600625ac, 'roundsGate'),
                (0x600625ac, 0x60062618, 'roundsRead'),
                (0x60062618, 0x60062642, 'roundsPack')]

COLUMN_RANGES = [(0x60062642 + 82 * index, 0x60062642 + 82 * (index + 1), f'roundsWord{index}')
                 for index in range(10)]

BYTE_RANGES = [(0x60062976 + 20 * index, 0x60062976 + 20 * (index + 1), f'roundsByte{index}')
               for index in range(17)] + [
    (0x60062aca + 18 * index, 0x60062aca + 18 * (index + 1), f'roundsByte{17 + index}')
    for index in range(10)]

TAIL_RANGES = [(0x60062b7e, 0x60062c62, 'roundsTailRead'), (0x60062c62, 0x60062c6e, 'roundsBox')]

THETA_RANGES = [(0x60062c6e, 0x60062d4c, 'ThetaBlock'), (0x60062d4c, 0x60062d74, 'ThetaFinish'),
                (0x60062d74, 0x60062dd8, 'ThetaXor'), (0x60062dd8, 0x60062e5a, 'ThetaStores')]

RHO_RANGES = [(0x60062e5a, 0x60062e64, 'RhoStart'), (0x60062f34, 0x60062f5c, 'RhoStart')]
SWITCH_RANGES = [(0x600635d6, 0x600635ec, 'RhoSwitch'), (0x600635ec, 0x6006364e, 'RhoCases'),
                 (0x6006364e, 0x6006365e, 'RhoDefault'), (0x6006365e, 0x60063660, 'RhoCases')]
RHO_READ_RANGES = [(0x60062f5c, 0x60062f74, 'RhoFirst')]

def rho_layout_ranges():
    ranges = []
    pc = 0x60062f74
    adjustment_bytes = {8: 8, 23: 2, 48: 8, 64: 2}
    for site in range(1, 88):
        if site in (48, 49, 86, 87):
            spill_bytes = 0
        elif site == 24 or site >= 30:
            spill_bytes = 2
        else:
            spill_bytes = 4
        end = pc + 12 + adjustment_bytes.get(site, 0) + 4 + spill_bytes
        ranges.append((pc, end, f'RhoSite{site}'))
        pc = end
    if pc != 0x600635d6:
        raise ValueError('unexpected end of rho layout')
    return ranges


RHO_LAYOUT_RANGES = rho_layout_ranges()
PI_RANGES = [(0x60062e64, 0x60062ea4, 'PiRotate'), (0x60062ea4, 0x60062f18, 'PiStores'),
             (0x60062f18, 0x60062f34, 'PiBack'),
             (0x60063660, 0x6006368a, 'PiIndex'), (0x6006368a, 0x600636a0, 'PiGate'),
             (0x600636a0, 0x60063900, 'PiBlock'), (0x60063900, 0x60063910, 'PiSelect')]
CHI_RANGES = [(0x60063910, 0x60063b3e, 'ChiHead'), (0x60063b3e, 0x60063bfc, 'ChiHeadStores'),
              (0x60063bfc, 0x60063c38, 'ChiIndex'), (0x60063c38, 0x60063cc4, 'ChiLow'),
              (0x60063cc4, 0x60063cc8, 'ChiCurrent'), (0x60063cc8, 0x60063cdc, 'ChiHigh'),
              (0x60063cdc, 0x60063ce0, 'ChiCurrent'), (0x60063ce0, 0x60063dae, 'ChiLeft'),
              (0x60063dae, 0x60063db2, 'ChiCurrent'), (0x60063db2, 0x60063e64, 'ChiRight'),
              (0x60063e64, 0x60063f14, 'ChiTail')]
IOTA_RANGES = [(0x600624e4, 0x600624ec, 'IotaCases'), (0x600624ec, 0x6006258a, 'IotaStores'),
               (0x60063f14, 0x60063f7c, 'IotaLoad'), (0x60063f7c, 0x60063fa0, 'IotaSwitch'),
               (0x60063fa0, 0x6006407c, 'IotaCases'), (0x6006407c, 0x600640a8, 'IotaDefault'),
               (0x600640a8, 0x600640b2, 'IotaCases')]
PERMUTATION_RANGES = (ROUND_RANGES + COLUMN_RANGES + BYTE_RANGES + TAIL_RANGES + THETA_RANGES +
                      RHO_RANGES + RHO_READ_RANGES + RHO_LAYOUT_RANGES + SWITCH_RANGES + PI_RANGES +
                      CHI_RANGES + IOTA_RANGES + [(0x6006258a, 0x6006258e, 'roundsReturn'),
                                                (0x600640b2, 0x600640ec, 'roundsReturn')])


def indexed_proof(namespace, ranges):
    count = len(ranges)
    alternatives = ' ∨ '.join(f'i = {index}' for index in range(count))
    cases = ' | '.join(['rfl'] * count)
    proofs = ''.join(f'  · exact linked_{name}\n' for _, _, name in ranges)
    return f'''
theorem linked{namespace} : {namespace}.Code witness := by
  intro index
  have cases : ∀ i : Fin {count}, {alternatives} := by decide +kernel
  rcases cases index with {cases}
{proofs}'''

TAIL_MODULES = ('SeventhGate', 'SeventhLoad', 'EighthGate', 'EighthLoad', 'PadHead',
                'PackBlock', 'LaneXor', 'WriteLane', 'WriteShifts', 'LoopGate', 'LoopSetup',
                'LoopReadStart', 'LoopByte', 'LoopReadGate', 'LoopZero', 'LoopXor',
                'LoopInFirst', 'LoopInMiddle', 'LoopInLast', 'LoopPack', 'LoopBack', 'LoopStores', 'LoopReturn')


def check_axioms(output, roots):
    allowed = {'propext', 'Quot.sound'}
    if not roots:
        raise SystemExit('missing axiom reports')
    for name in roots:
        prefix = f"'{name}' depends on axioms: ["
        reports = [line for line in output.splitlines() if line.startswith(f"'{name}' ")]
        if reports == [f"'{name}' does not depend on any axioms"]:
            continue
        if len(reports) == 1 and reports[0].startswith(prefix) and reports[0].endswith(']'):
            if set(reports[0][len(prefix):-1].split(', ')) <= allowed:
                continue
        raise SystemExit(f'unexpected axiom report for {name}')


def build(env, folder, module):
    source = Path('verification', module + '.lean')
    output = folder / source.with_suffix('.olean')
    report = subprocess.run(['lean', '-DwarningAsError=true', '-o', output, source],
                            cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE)
    print(report.stdout, end='')
    report.check_returncode()
    roots = [line.split()[-1] for line in (ROOT / source).read_text().splitlines()
             if line.startswith('#print axioms ')]
    check_axioms(report.stdout, roots)


def check_source(env, source, mutant):
    check = subprocess.run(['lean', '-DwarningAsError=true', '--stdin'], input=source, cwd=ROOT,
                           env=env, text=True, stdout=subprocess.PIPE)
    if mutant:
        if not check.returncode or 'decide' not in check.stdout or 'false' not in check.stdout:
            raise SystemExit('expected failed byte certificate: ' + check.stdout)
    else:
        print(check.stdout, end='')
        check.check_returncode()
    return check.stdout


def bind(env, pc, code, inline_pc, inline_code, mutant=False):
    source = f'''import verification.RV32Acknowledge
open LeanKey.Machine LeanNative.RV32Leaf
theorem linkedBytes : entry = {pc} ∧ bodyBytes = {list(code)} := by decide +kernel
theorem linkedInline : inlineEntry = {inline_pc} ∧ inlineBytes = {list(inline_code)} := by decide +kernel
theorem linkedAck (fetch : Fetch) (regs : Reg → UInt32)
    (loaded : Loaded fetch {pc} {list(code)}) :
    Reaches fetch (steps regs) ⟨{pc}, regs⟩
      (result regs (Spec.Fast.Journal.ack (regs 10) (regs 11, regs 12) (regs 13, regs 14))) := by
  rw [← linkedBytes.1, ← linkedBytes.2] at loaded
  rw [← linkedBytes.1]
  exact acknowledge_refines fetch regs loaded
#print axioms linkedAck
'''
    output = check_source(env, source, mutant)
    if not mutant:
        check_axioms(output, ['linkedAck'])


def bind_coherent(env, pc, code, mutant=False):
    source = f'''import verification.RV32Coherent
open LeanKey.Machine.Coherent
theorem linkedCoherent : entry = {pc} ∧ image = {list(code)} := by decide +kernel
'''
    check_source(env, source, mutant)


def bind_wipe(env, box_pc, box_code, pc, code, mutant=False):
    source = f'''import verification.RV32Wipe
open LeanKey.Machine.Wipe
theorem linkedBox : boxPC = {box_pc} ∧ boxBytes = {list(box_code)} := by decide +kernel
theorem linkedWipe : entry = {pc} ∧ image = {list(code)} := by decide +kernel
'''
    check_source(env, source, mutant)


def bind_frame(env, base, body, box_pc, box_code, finish_pc, finish_code, mutant=False,
               extended_mutant=None, *, keygen_pc, keygen_code, address_pc, address_code, seal_pc,
               seal_code, sign_pc, sponge_pc, sponge_code, memset_pc, memset_code,
               xor_pc, xor_code, rounds_pc, rounds_code, round_tables, leaves_pc, leaves_code, levels_pc, levels_code,
               wots_pc, wots_code, chain_pc, chain_code, bridge=False):
    extended = not mutant or extended_mutant is not None
    imports = ('import verification.RV32KeygenFrame\nimport verification.RV32KeygenInit\n'
               'import verification.RV32CryptoReject\nimport verification.RV32Reject\n'
               'import verification.RV32CryptoFlag\nimport verification.RV32SealCall\n'
               'import verification.RV32SignCall\n'
               'import verification.RV32SealFrame\nimport verification.RV32SealStart\n'
               'import verification.RV32SealPrefix\nimport verification.RV32SealMiddle\n'
               'import verification.RV32SealSuffix\n'
               'import verification.RV32TreeStore\n'
               if extended else '')
    if extended:
        imports += ''.join(f'import verification.{module}\n' for module in PREFIX_MODULES)
    if bridge:
        imports += 'import verification.RV32WotsComplete\nimport verification.RV32LeafBody\n'
        imports += 'import verification.RV32SignerEntry\n'
    def chunks(code):
        return [list(code[i:i + 32]) for i in range(0, len(code), 32)]
    source = f'''import verification.RV32Frame
import verification.RV32FinishFrame
import verification.RV32Admission
{imports}open LeanKey.Machine LeanNative.RV32Leaf
def linkedBody : List UInt8 := {list(body)}
def linkedFinish : List (List UInt8) := {chunks(finish_code)}
def linkedAddress : List (List UInt8) := {chunks(address_code)}
def linkedKeygenLo : List (List UInt8) := {chunks(keygen_code[:0x1800])}
def linkedKeygenHi : List (List UInt8) := {chunks(keygen_code[0x1800:])}
def linkedSponge : List (List UInt8) := {chunks(sponge_code)}
def linkedLeaves : List (List UInt8) := {chunks(leaves_code)}
def linkedLevels : List (List UInt8) := {chunks(levels_code)}
def linkedWots : List (List UInt8) := {chunks(wots_code)}
def linkedChain : List (List UInt8) := {chunks(chain_code)}
def linkedXor : List (List UInt8) := {chunks(xor_code)}
def linkedRounds : List (List UInt8) := {chunks(rounds_code)}
def linkedROM : Fetch := fun addr => ({list(round_tables)} : List UInt8)[(addr - 0x60074354).toNat]?
def witness : Fetch := fun addr =>
  if {finish_pc} ≤ addr ∧ addr < {finish_pc + len(finish_code)} then
    let offset := (addr - {finish_pc}).toNat
    (linkedFinish[offset / 32]?).bind (fun chunk => chunk[offset % 32]?)
  else if {keygen_pc} ≤ addr ∧ addr < {keygen_pc + len(keygen_code)} then
    let offset := (addr - {keygen_pc}).toNat
    let row := if offset < 0x1800 then linkedKeygenLo[offset / 32]?
      else linkedKeygenHi[(offset - 0x1800) / 32]?
    row.bind (fun chunk => chunk[offset % 32]?)
  else if {seal_pc} ≤ addr ∧ addr < {seal_pc + len(seal_code)} then
    ({list(seal_code)} : List UInt8)[(addr - {seal_pc}).toNat]?
  else if {address_pc} ≤ addr ∧ addr < {address_pc + len(address_code)} then
    let offset := (addr - {address_pc}).toNat
    (linkedAddress[offset / 32]?).bind (fun chunk => chunk[offset % 32]?)
  else if {sponge_pc} ≤ addr ∧ addr < {sponge_pc + len(sponge_code)} then
    let offset := (addr - {sponge_pc}).toNat
    (linkedSponge[offset / 32]?).bind (fun chunk => chunk[offset % 32]?)
  else if {levels_pc} ≤ addr ∧ addr < {levels_pc + len(levels_code)} then
    let offset := (addr - {levels_pc}).toNat
    (linkedLevels[offset / 32]?).bind (fun chunk => chunk[offset % 32]?)
  else if {leaves_pc} ≤ addr ∧ addr < {leaves_pc + len(leaves_code)} then
    let offset := (addr - {leaves_pc}).toNat
    (linkedLeaves[offset / 32]?).bind (fun chunk => chunk[offset % 32]?)
  else if {wots_pc} ≤ addr ∧ addr < {wots_pc + len(wots_code)} then
    let offset := (addr - {wots_pc}).toNat
    (linkedWots[offset / 32]?).bind (fun chunk => chunk[offset % 32]?)
  else if {chain_pc} ≤ addr ∧ addr < {chain_pc + len(chain_code)} then
    let offset := (addr - {chain_pc}).toNat
    (linkedChain[offset / 32]?).bind (fun chunk => chunk[offset % 32]?)
  else if {xor_pc} ≤ addr ∧ addr < {xor_pc + len(xor_code)} then
    let offset := (addr - {xor_pc}).toNat
    (linkedXor[offset / 32]?).bind (fun chunk => chunk[offset % 32]?)
  else if {rounds_pc} ≤ addr ∧ addr < {rounds_pc + len(rounds_code)} then
    let offset := (addr - {rounds_pc}).toNat
    (linkedRounds[offset / 32]?).bind (fun chunk => chunk[offset % 32]?)
  else if {memset_pc} ≤ addr ∧ addr < {memset_pc + len(memset_code)} then
    ({list(memset_code)} : List UInt8)[(addr - {memset_pc}).toNat]?
  else if addr < {base} then ({list(box_code)} : List UInt8)[(addr - {box_pc}).toNat]?
  else linkedBody[(addr - {base}).toNat]?
theorem linkedFrame : Frame.entry = {base} ∧ Frame.finishPC = {finish_pc} ∧
    Frame.header ++ Coherent.image ++ Wipe.image ++ Frame.restore ++ Frame.ret ++
      inlineBytes ++ Frame.restore ++ Frame.tailJump ++ [0, 0] = linkedBody := by decide +kernel
theorem linkedFinishFrame : Frame.finishPC = {finish_pc} ∧
    FinishFrame.header = {list(finish_code[:12])} := by decide +kernel
theorem linkedAdmission : Admission.entry = {finish_pc + 12} ∧
    Admission.image = {list(finish_code[12:38])} := by decide +kernel
'''
    if extended:
        certificates = {
            'tree': ('Loaded witness TreeStore.entry TreeStore.image',
                     'simp only [Loaded, TreeStore.entry, TreeStore.image, UInt32.reduceAdd]\n'
                     "  repeat' apply And.intro\n  all_goals decide +kernel"),
            'keygen': (f'Loaded witness KeygenCall.entry KeygenCall.image ∧ KeygenCall.target = {keygen_pc}',
                       'simp only [Loaded, KeygenCall.entry, KeygenCall.image, UInt32.reduceAdd]\n  decide +kernel'),
            'frame': ('Loaded witness KeygenCall.target KeygenFrame.header',
                      'simp only [Loaded, KeygenCall.target, KeygenFrame.header, UInt32.reduceAdd]\n  decide +kernel'),
            'init': (f'Loaded witness KeygenInit.entry KeygenInit.image ∧ KeygenInit.target = {address_pc}',
                     'simp only [Loaded, KeygenInit.entry, KeygenInit.image, UInt32.reduceAdd]\n'
                     "  repeat' apply And.intro\n  all_goals decide +kernel"),
            'crypto': ('CryptoReject.Layout witness', 'decide +kernel'),
            'flag': ('CryptoFlag.Layout witness', 'decide +kernel'),
            'seal': (f'Loaded witness SealCall.entry SealCall.image ∧ SealCall.target = {seal_pc}',
                     'simp only [Loaded, SealCall.entry, SealCall.image, UInt32.reduceAdd]\n  decide +kernel'),
            'sign': (f'Loaded witness SignCall.entry SignCall.image ∧ SignCall.target = {sign_pc}',
                     'simp only [Loaded, SignCall.entry, SignCall.image, UInt32.reduceAdd]\n  decide +kernel'),
            'common': ('Clear.Region witness 0x60073f4c', 'decide +kernel'),
            'stale': ('Clear.Region witness 0x60073fae', 'decide +kernel'),
            'jump': ('fetchInst witness 0x60073fd8 = some (.jump 0xffffff9e)', 'decide +kernel'),
            'restore': ('Loaded witness 0x60073f94 FinishFrame.restore',
                        'simp only [Loaded, FinishFrame.restore, UInt32.reduceAdd]\n  decide +kernel'),
            'scalarTail': ('Loaded witness 0x60073f32 Reject.scalarBytes',
                           'simp only [Loaded, Reject.scalarBytes, UInt32.reduceAdd]\n  decide +kernel'),
            'suffixTail': ('Loaded witness 0x60073f82 Reject.suffixBytes',
                           'simp only [Loaded, Reject.suffixBytes, UInt32.reduceAdd]\n  decide +kernel'),
            'header': ('Loaded witness Message.entry Message.header',
                       'simp only [Loaded, Message.entry, Message.header, UInt32.reduceAdd]\n'
                       '  decide +kernel'),
            'ticket': ('Loaded witness Ticket.entry Ticket.image',
                       'simp only [Loaded, Ticket.entry, Ticket.image, UInt32.reduceAdd]\n'
                       '  decide +kernel'),
        }
        for name, pc, image in [
            ('sealHeader', 'SealCall.target', 'SealFrame.header'),
            ('sealStart', 'SealStart.entry', 'SealStart.image'),
            ('sealPrefix', 'SealPrefix.entry', 'SealPrefix.image'),
            ('sealMiddle', 'SealMiddle.entry', 'SealMiddle.image'),
            ('sealSuffix', 'SealSuffix.entry', 'SealSuffix.image'),
            ('sealFooter', '0x60066078', 'SealFrame.footer'),
            ('domain', 'DomainStore.entry', 'DomainStore.image'),
            ('shake', 'ShakeEntry.entry', 'ShakeEntry.image'),
            ('spongeFrame', 'SpongeFrame.entry', 'SpongeFrame.header'),
            ('spongeSetup', 'SpongeSetup.entry', 'SpongeSetup.image'),
            ('memsetCall', 'BoxSeries.entry', 'BoxSeries.image'),
            ('memset', 'Memset.entry', 'Memset.image'),
            ('blockTest', 'AbsorbCall.entry', 'AbsorbCall.test'),
            ('shortBlock', 'AbsorbCall.short', 'AbsorbCall.image'),
            ('roundsCall', 'RoundsCall.entry', 'RoundsCall.image'),
            ('xorFrame', 'XorFrame.entry', 'XorFrame.header'),
            ('xorSetup', 'XorSetup.entry', 'XorSetup.image'),
            ('xorIndex', 'XorIndex.entry', 'XorIndex.image'),
        ]:
            definitions = [image] if pc.startswith('0x') else [pc, image]
            certificates[name] = (
                f'Loaded witness {pc} {image}',
                f'simp only [Loaded, {", ".join(definitions)}, UInt32.reduceAdd]\n'
                "  repeat' apply And.intro\n  all_goals decide +kernel")
        certificates['xorLoads'] = ('LaneLoad.Layout witness', 'decide +kernel')
        for _, _, name in ROUND_RANGES:
            certificates[name] = (f'{name[0].upper()}{name[1:]}.Code witness', 'decide +kernel')
        for index, (start, _, name) in enumerate(COLUMN_RANGES):
            offset = 32 + 40 * (index // 2) + 4 * (index % 2)
            certificates[name] = (f'RoundsWord.Code witness {start} {offset} {360 - 4 * index}', 'decide +kernel')
        for index, (start, _, name) in enumerate(BYTE_RANGES):
            offset = 8 + 40 * (index // 8) + index % 8
            short = 'true' if index >= 17 else 'false'
            certificates[name] = (f'RoundsByte.Code witness {start} {offset} {320 - 4 * index} {short}',
                                  'decide +kernel')
        certificates['roundsTailRead'] = ('RoundsTailRead.Code witness', 'decide +kernel')
        certificates['roundsBox'] = ('CopyBlock.Call witness 0x60062c62', 'decide +kernel')
        certificates['RhoTable'] = ('RhoTable.Table linkedROM', 'decide +kernel')
        certificates['IotaTable'] = ('IotaTable.Table linkedROM', 'decide +kernel')
        certificates['IotaProtected'] = ('IotaTable.Protected Frame.sampleRam', 'decide +kernel')
        certificates['roundsReturn'] = ('RoundsReturn.Code witness', 'decide +kernel')
        certificates['SqueezeCycle'] = ('SqueezeCycle.Code witness', 'decide +kernel')
        certificates['SqueezeResume'] = ('SqueezeCycle.ResumeCode witness', 'decide +kernel')
        certificates['SqueezeFinish'] = ('fetchInst witness 0x60065952 = some (.compact .add 20 0 18)', 'decide +kernel')
        certificates['leavesAddress'] = ('LeavesSetup.CallCode witness', 'decide +kernel')
        certificates['LevelsCall'] = ('LevelsCall.Code witness', 'decide +kernel')
        certificates['LevelsFrame'] = ('LevelsFrame.Code witness', 'decide +kernel')
        for name in ('LevelsSetup', 'LevelsBack', 'LevelsAddressCall', 'ParentSetup', 'ParentBack',
                     'ParentIndex', 'ParentHash', 'RootCopy', 'LevelsPop'):
            certificates[name] = (f'{name}.Code witness', 'decide +kernel')
        certificates['ParentCopies'] = ('∀ index : Fin 36, ParentCopy.Code witness index', 'decide +kernel')
        certificates['ParentResume'] = ('ParentHash.BackCode witness', 'decide +kernel')
        certificates['ExtendAddr'] = ('ExtendCall.AddressCode witness', 'decide +kernel')
        certificates['ExtendSeed'] = ('∀ index : Fin 32, ExtendCall.ByteCode witness index', 'decide +kernel')
        certificates['ExtendShake'] = ('ExtendCall.SpongeCode witness', 'decide +kernel')
        certificates['ExtendAddress'] = ('∀ i : Fin 8, ExtendRound.AddrCode witness i', 'decide +kernel')
        certificates['ExtendPairs'] = ('∀ i : Fin 8, ∀ right : Bool, ∀ j : Fin 18, ExtendPairs.Code witness i right j', 'decide +kernel')
        certificates['ExtendHash'] = ('∀ i : Fin 8, ExtendRound.HashCode witness i', 'decide +kernel')
        certificates['ExtendExit'] = ('ExtendExit.Code witness', 'decide +kernel')
        certificates['LeafCopies'] = ('∀ index : Fin 32, LeafCopy.Code witness index', 'decide +kernel')
        certificates['LeafPublicCopies'] = ('∀ index : Fin 40, LeafPublicCopy.Code witness index', 'decide +kernel')
        certificates['WotsSave'] = ('WotsHead.SaveCode witness', 'decide +kernel')
        certificates['WotsSpills'] = ('∀ index : Fin 9, WotsLoad.Code witness index', 'decide +kernel')
        certificates['WotsPointers'] = ('∀ index : Fin 7, WotsPointers.Code witness index', 'decide +kernel')
        certificates['WotsLast'] = ('WotsPointers.FinalCode witness', 'decide +kernel')
        certificates['WotsInvoke'] = ('WotsInvoke.Code witness', 'decide +kernel')
        certificates['BackHead'] = ('WotsBackHead.Code witness', 'decide +kernel')
        certificates['BackSlots'] = ('∀ index : Fin 9, WotsBackSlots.Code witness index', 'decide +kernel')
        certificates['BackRegs'] = ('∀ index : Fin 7, WotsBackRegs.Code witness index', 'decide +kernel')
        certificates['BackLast'] = ('WotsBackRegs.LastCode witness', 'decide +kernel')
        certificates['NextSetup'] = ('WotsNext.SetupCode witness', 'decide +kernel')
        certificates['NextIndex'] = ('WotsNext.Code witness', 'decide +kernel')
        certificates['GuardHead'] = ('WotsGuardHead.Code witness', 'decide +kernel')
        certificates['Guards'] = ('∀ index : Fin 12, WotsGuard.Code witness index', 'decide +kernel')
        certificates['GuardTail'] = ('WotsGuardTail.Code witness', 'decide +kernel')
        certificates['NextCall'] = ('WotsInvoke.NextCode witness', 'decide +kernel')
        certificates['WotsExit'] = ('WotsExit.Code witness', 'decide +kernel')
        certificates['WotsPop'] = ('WotsExit.ReturnCode witness', 'decide +kernel')
        certificates['WotsPut'] = ('WotsPut.Code witness', 'decide +kernel')
        certificates['WholeGate'] = ('WholeCall.Code witness', 'decide +kernel')
        certificates['WholeInvoke'] = ('WholeCall.Invoke witness', 'decide +kernel')
        certificates['WholeHead'] = ('WholeHead.Code witness', 'decide +kernel')
        certificates['WholeXor'] = ('WholeXor.Code witness', 'decide +kernel')
        certificates['WholeEarly'] = ('WholeEarly.Code witness', 'decide +kernel')
        certificates['WholeLate'] = ('WholeLate.Code witness', 'decide +kernel')
        for part in ('FullFirst', 'FullLast', 'FullPack'):
            certificates[part] = (f'{part}.Code witness', 'decide +kernel')
        certificates['WholeRead'] = ('∀ index : Fin 8, WholeRead.Code witness index', 'decide +kernel')
        for part in ('RoundsCode', 'BackCode', 'FinalCode'):
            certificates[f'Whole{part}'] = (f'WholeResume.{part} witness', 'decide +kernel')
        certificates['ChainFrame'] = ('ChainFrame.Code witness', 'decide +kernel')
        certificates['ChainSetup'] = ('ChainSetup.Code witness', 'decide +kernel')
        certificates['ChainReturn'] = ('ChainFrame.ReturnCode witness', 'decide +kernel')
        certificates['ChainWord'] = ('ChainWord.Code witness', 'decide +kernel')
        certificates['ChainCall'] = ('ChainCall.Code witness', 'decide +kernel')
        certificates['ChainBack'] = ('ChainCall.BackCode witness', 'decide +kernel')
        for site in ('SeedSponge', 'SecondAddress', 'WotsChains', 'ThirdAddress'):
            certificates[f'Leaf{site}'] = (f'LeafCalls.{site}.Code witness', 'decide +kernel')
        for name in ('SqueezeSetup', 'SqueezeRead', 'SqueezeLast', 'SqueezePack', 'SqueezeTail', 'SpongeReturn',
                     'LeavesCall', 'LeavesFrame', 'LeavesSetup', 'LeavesBack', 'LeavesPop', 'LeafHashCall', 'WotsFrame', 'WotsMode', 'WotsIndex', 'WotsHead'):
            certificates[name] = (f'{name}.Code witness', 'decide +kernel')
        certificates['RhoFirst'] = ('RhoByte.First witness', 'decide +kernel')
        for site, (_, _, name) in enumerate(RHO_LAYOUT_RANGES, start=1):
            certificates[name] = (f'RhoLayout.Site witness {site}', 'decide +kernel')
        for _, _, name in THETA_RANGES + RHO_RANGES + SWITCH_RANGES + PI_RANGES + CHI_RANGES + IOTA_RANGES:
            certificates[name] = (f'{name}.Code witness', 'decide +kernel')
        certificates['laneSweep'] = ('LaneSweep.Layout witness', '''simp only [LaneSweep.Layout,
    LaneSweep.check, LaneSweep.parts, LaneSweep.Part.next, LaneSweep.Part.loadPC,
    LaneSweep.Part.addPC, Option.isSome, Bool.false_eq_true, ↓reduceIte, UInt32.reduceAdd,
    Bool.and_eq_true, decide_eq_true_eq, List.isEmpty, and_true]
  decide +kernel''')
        certificates['inputGate'] = (
            'InputGate.Code witness',
            'simp only [InputGate.Code, Loaded, InputGate.entry, InputGate.image, UInt32.reduceAdd]\n'
            "  repeat' apply And.intro\n  all_goals decide +kernel")
        certificates['inputLoad'] = (
            'RegionRead.Layout witness',
            'simp only [RegionRead.Layout, RegionRead.Code, RegionRead.Tail, UInt32.reduceAdd]\n'
            "  repeat' apply And.intro\n  all_goals decide +kernel")
        certificates['second'] = (
            'SecondGate.Code witness 0x6006424a ∧ SecondGate.Code witness 0x6006436a',
            'constructor <;> decide +kernel')
        certificates['secondZero'] = ('fetchInst witness 0x60064250 = some (.li 19 0)', 'decide +kernel')
        certificates['third'] = (
            'ThirdGate.Code witness 0x60064396 ∧ ThirdGate.Code witness 0x60064252 ∧ '
            'LaneLoad.Save witness 0x60064280 10 12 ∧ LaneLoad.Save witness 0x6006439e 0 12',
            'simp only [ThirdGate.Code, LaneLoad.Save, UInt32.reduceAdd]\n'
            "  repeat' apply And.intro\n  all_goals decide +kernel")
        certificates['fourth'] = (
            'FourthGate.Code witness 0x60064282 ∧ FourthGate.Code witness 0x600643a0 ∧ '
            'fetchInst witness 0x6006428a = some (.li 8 0)',
            'simp only [FourthGate.Code, UInt32.reduceAdd]\n'
            "  repeat' apply And.intro\n  all_goals decide +kernel")
        certificates['fifth'] = (
            'FifthGate.Code witness 0x600643ce ∧ FifthGate.Code witness 0x6006428c ∧ '
            'fetchInst witness 0x600643d6 = some (.li 20 0)',
            'simp only [FifthGate.Code, LaneLoad.Save, UInt32.reduceAdd]\n'
            "  repeat' apply And.intro\n  all_goals decide +kernel")
        certificates['sixthGate'] = (
            'SixthGate.Code witness',
            'simp only [SixthGate.Code, Loaded, UInt32.reduceAdd]\n'
            "  repeat' apply And.intro\n  all_goals decide +kernel")
        certificates['sixthLoad'] = (
            'SixthLoad.Code witness',
            "unfold SixthLoad.Code\n  repeat' apply And.intro\n  all_goals decide +kernel")
        certificates['sixthRestore'] = (
            'fetchInst witness 0x6006440a = none ∧ '
            'LeanNative.RV32Memory.storeAt witness 0x6006440a = none ∧ '
            'LeanNative.RV32Memory.stackAt witness 0x6006440a = some ⟨false, 25, 116⟩',
            "repeat' apply And.intro\n  all_goals decide +kernel")
        for module in TAIL_MODULES:
            predicate = 'Layout' if module == 'LoopByte' else 'Code'
            certificates[module] = (f'{module}.{predicate} witness', 'decide +kernel')
        certificates['inputZero'] = ('fetchInst witness 0x60064368 = some (.li 24 0)', 'decide +kernel')
        certificates['sealTrap'] = ('Loaded witness 0x60066090 [0, 0]',
                                    'simp only [Loaded, UInt32.reduceAdd]\n  decide +kernel')
        for pc, lower in [(0x60073f26, 0x51a), (0x60073f40, 0x500),
                          (0x60073fa2, 0x49e), (0x60073f76, 0x4ca)]:
            certificates[f'call{pc:x}'] = (f'BoxCall.Code witness {pc} 0xfffee000 {lower}', 'decide +kernel')
        for index in range(36):
            certificates[f'message{index}'] = (f'Message.Code witness {index}', 'decide +kernel')
        address_parts = {
            'addressHeader': ('KeygenInit.target', 'AddressFrame.header'),
            'addressSetup': ('AddressSetup.entry', 'AddressSetup.image'),
            'layer': ('AddressFields.Layer.entry', 'AddressFields.Layer.image'),
            'kind': ('AddressFields.Kind.entry', 'AddressFields.Kind.image'),
            'addressFooter': ('0x60065e66', 'AddressFrame.footer'),
            'addressTrap': ('0x60065e7c', '[0, 0]'),
        }
        for block in ['leaf', 'word2', 'word3']:
            address_parts[block] = (f'(PutWord.entry .{block})', f'(PutWord.image .{block})')
        for name, (pc, image) in address_parts.items():
            unfolds = [term.split()[0].strip('(') for term in (pc, image) if '.' in term]
            proof = 'simp only [' + ', '.join(['Loaded', *unfolds, 'UInt32.reduceAdd']) + ']'
            certificates[name] = (f'Loaded witness {pc} {image}',
                                  proof + "\n  repeat' apply And.intro\n  all_goals decide +kernel")
        for index in range(18):
            certificates[f'copy{index}'] = (f'CopyBlock.Code witness {index}', 'decide +kernel')
        for index in range(32):
            certificates[f'seed{index}'] = (f'SeedBlock.Code witness {index}', 'decide +kernel')
        for index in range(199):
            certificates[f'box{index}'] = (f'BoxSeries.Code witness {index}', 'decide +kernel')
        for name, (claim, proof) in certificates.items():
            if extended_mutant is None or name == extended_mutant:
                if name.startswith(('rounds', 'Theta', 'Rho', 'Pi', 'Chi', 'Iota', 'Squeeze', 'Leaves', 'Leaf', 'Wots', 'Extend')) or name in (
                        'domain', 'laneSweep', 'inputGate', 'inputLoad', *TAIL_MODULES):
                    source += '\nset_option maxRecDepth 4096 in\nset_option maxHeartbeats 2000000 in\n'
                source += f'\ntheorem linked_{name} : {claim} := by\n  {proof}\n'
    if not mutant:
        source += '''
private theorem extendBoxes {n : Nat}
    (prior : ∀ i < n, BoxSeries.Code witness i) (current : BoxSeries.Code witness n) :
    ∀ i < n + 1, BoxSeries.Code witness i := by
  intro i bound
  rcases Nat.lt_succ_iff_lt_or_eq.mp bound with lt | rfl
  · exact prior i lt
  · exact current
private theorem boxes0 : ∀ i < 0, BoxSeries.Code witness i := by omega
'''
        for start in range(0, 199, 16):
            stop = min(start + 16, 199)
            proof = f'boxes{start}'
            for index in range(start, stop):
                proof = f'(extendBoxes {proof} linked_box{index})'
            source += f'private theorem boxes{stop} : ∀ i < {stop}, BoxSeries.Code witness i := {proof}\n'
        for count, namespace, prefix, theorem in [(36, 'Message', 'message', 'linkedMessages'),
                                                   (18, 'CopyBlock', 'copy', 'linkedCopies'),
                                                   (32, 'SeedBlock', 'seed', 'linkedSeeds')]:
            alternatives = ' ∨ '.join(f'index.val = {i}' for i in range(count))
            source += f'''
theorem {theorem} : ∀ index : Fin {count}, {namespace}.Code witness index.val := by
  intro index
  have bound := index.isLt
  have cases : {alternatives} := by omega
  rcases cases with {' | '.join('h' for _ in range(count))}
'''
            for index in range(count):
                source += f'  · simpa only [h] using linked_{prefix}{index}\n'
        claims = ' ∧ '.join(certificates[name][0] for name in address_parts)
        proofs = ', '.join(f'linked_{name}' for name in address_parts)
        source += f'''
theorem linkedAddressLayout : {claims} ∧ (∀ index : Fin 18, CopyBlock.Code witness index.val) :=
  ⟨{proofs}, linkedCopies⟩
'''
        source += '''
theorem simultaneous : Message.Layout witness ∧ Reject.Layout witness ∧
    Loaded witness KeygenCall.entry KeygenCall.image ∧ Loaded witness KeygenCall.target KeygenFrame.header ∧
    Loaded witness KeygenInit.entry KeygenInit.image ∧ CryptoReject.Layout witness ∧
    CryptoFlag.Layout witness ∧ Loaded witness SealCall.entry SealCall.image ∧
    Loaded witness SignCall.entry SignCall.image ∧ Loaded witness SealCall.target SealFrame.header ∧
    Loaded witness SealStart.entry SealStart.image ∧ Loaded witness SealPrefix.entry SealPrefix.image ∧
    Loaded witness SealMiddle.entry SealMiddle.image ∧ Loaded witness SealSuffix.entry SealSuffix.image ∧
    Loaded witness 0x60066078 SealFrame.footer ∧ Loaded witness 0x60066090 [0, 0] ∧
    Loaded witness TreeStore.entry TreeStore.image ∧
    Loaded witness DomainStore.entry DomainStore.image ∧
    (∀ index : Fin 32, SeedBlock.Code witness index.val) ∧ Loaded witness ShakeEntry.entry ShakeEntry.image ∧
    Loaded witness SpongeFrame.entry SpongeFrame.header ∧ Loaded witness SpongeSetup.entry SpongeSetup.image ∧
    (∀ i : Fin 199, BoxSeries.Code witness i.val) ∧ Loaded witness BoxSeries.entry BoxSeries.image ∧
    Loaded witness Memset.entry Memset.image ∧
    Loaded witness AbsorbCall.entry AbsorbCall.test ∧ Loaded witness AbsorbCall.short AbsorbCall.image ∧
    ''' + claims + ''' ∧ (∀ index : Fin 18, CopyBlock.Code witness index.val) := by
  refine ⟨⟨⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_,
    linked_header, linkedMessages, linked_ticket⟩,
    ⟨⟨linked_call60073f26, linked_scalarTail, linked_call60073f40, linked_call60073fa2,
       linked_call60073f76, linked_suffixTail⟩, linked_common, linked_stale, linked_jump, linked_restore⟩,
    linked_keygen.1, linked_frame, linked_init.1, linked_crypto, linked_flag, linked_seal.1, linked_sign.1,
    linked_sealHeader, linked_sealStart, linked_sealPrefix, linked_sealMiddle, linked_sealSuffix,
    linked_sealFooter, linked_sealTrap, linked_tree, linked_domain, linkedSeeds, linked_shake,
    linked_spongeFrame, linked_spongeSetup, (fun i => boxes199 i.val i.isLt),
    linked_memsetCall, linked_memset, linked_blockTest, linked_shortBlock, linkedAddressLayout⟩
  all_goals
    simp only [Loaded, Coherent.image, Wipe.image, Wipe.boxBytes, Coherent.entry, Wipe.entry,
      Wipe.boxPC, Frame.entry, Frame.header, Frame.restore, Frame.ret, Frame.tailJump,
      Frame.finishPC, FinishFrame.header, Admission.entry, Admission.image,
      inlineEntry, inlineBytes, UInt32.reduceAdd]
    repeat' first | apply And.intro | exact True.intro | decide +kernel
#print axioms simultaneous
#print axioms linked_laneSweep
'''
    if bridge:
        source += '\nset_option synthInstance.maxSize 4096 in\n'
        source += 'set_option maxRecDepth 4096 in\nset_option maxHeartbeats 2000000 in\n'
        source += indexed_proof('RhoLayout', RHO_LAYOUT_RANGES)
        source += '#print axioms linkedRhoLayout\n'
        source += indexed_proof('RoundsColumn', COLUMN_RANGES)
        source += indexed_proof('RoundsBytes', BYTE_RANGES)
        source += '''
theorem linkedFirstBlock : FirstBlock.Code witness := by
  have runtime := simultaneous.1.frame.wipe.runtime
  refine ⟨simultaneous.1, simultaneous.2.1, linked_keygen.1, linked_frame, linked_init.1,
    ⟨⟨linked_addressHeader, linked_addressSetup, linkedCopies,
      ⟨runtime, linked_layer, linked_tree, linked_kind, ?_⟩, linked_addressFooter⟩,
      linked_domain, linkedSeeds, linked_shake⟩,
    ⟨linked_spongeFrame, linked_spongeSetup, runtime, fun i => boxes199 i.val i.isLt,
      linked_memsetCall, linked_memset⟩, linked_blockTest, linked_shortBlock⟩
  intro block
  cases block
  · exact linked_leaf
  · exact linked_word2
  · exact linked_word3

theorem linkedFirstLane : FirstLane.Code witness :=
  ⟨linkedFirstBlock, linked_xorFrame, linked_xorSetup, linked_xorIndex, linked_xorLoads⟩

open LeanNative LeanKey.Fast in
theorem linkedStateRead (regs : Frame.Regs) (data : RV32Memory.Bytes) (input : Buf)
    (rep : Frame.Represents data input) (lane : UInt32) (active : lane < 17)
    (ready : LaneSweep.Ready regs 1629486784 lane) :
    ∃ final, RV32Memory.run witness Frame.sampleRam 100 ⟨⟨XorIndex.entry, regs⟩, data⟩ = some final ∧
      final.cpu.pc = 0x60064212 ∧ Frame.Represents final.data input ∧
      LanePack.Values final.data 1629486784 input lane ∧
      LaneDispatch.packed final.data 1629486784 = ld input lane (UInt32.lt_trans active (by decide)) ∧
      StateRead.Flow regs final.cpu.regs lane := by
  have stack := LaneDispatch.stack_witness (Frame.sampleRegs 0x611ffff0) rfl
  obtain ⟨_, _, _, addr, byteSlot, apart⟩ := stack.first.inner
  exact StateRead.refines linked_xorIndex linked_xorLoads.1 linked_laneSweep
    linkedFirstBlock.clear.runtime Frame.stack_witness.2.2.1 apart
    ⟨addr, byteSlot, stack.safe⟩ input rep lane active ready

open LeanNative LeanKey.Fast LaneDispatch in
theorem linkedInputRead (regs : Frame.Regs) (data : RV32Memory.Bytes) (input : Buf)
    (rep : Frame.Represents data input) (index : UInt32) (active : index < 17)
    (ready : LaneSweep.Ready regs 1629486784 index) (region : Region)
    (off : regs 21 = region.off) (len : regs 22 = region.len) (fin : regs 18 = 1) :
    let pos := regs 25 + offset index
    let start := InputDispatch.path pos region.len
    let next := SecondRead.path (pos + 1) region.len
    ∃ final, RV32Memory.run witness Frame.sampleRam (start.1 + next.1)
        ⟨⟨XorIndex.entry, regs⟩, data⟩ = some final ∧
      final.cpu.pc = next.2 ∧ Frame.Represents final.data input ∧
      packed final.data 1629486784 = ld input index (UInt32.lt_trans active (by decide)) ∧
      final.cpu.regs 24 = (rdz input region pos).toUInt32 ∧
      final.cpu.regs 19 = (rdz input region (pos + 1)).toUInt32 :=
  SecondRead.lane linkedFirstLane linked_laneSweep linked_inputGate linked_inputZero
    ⟨linked_second, linked_secondZero, linked_inputLoad⟩ regs data input rep index active ready region off len fin

theorem linkedRoundsBody : Permutation.Code witness linkedROM := by
  have thetaCode : RoundTheta.Code witness := ⟨linkedFirstLane.block.clear.runtime, linked_roundsGate,
    linked_roundsRead, linked_roundsPack, linkedRoundsColumn, linkedRoundsBytes, linked_roundsTailRead,
    linked_roundsBox, linked_ThetaBlock, linked_ThetaFinish, linked_ThetaXor, linked_ThetaStores⟩
  have piCode : PiSweep.Code witness linkedROM := ⟨linkedFirstLane.block.clear.runtime,
    linked_RhoStart, linked_RhoFirst, linkedRhoLayout, linked_RhoSwitch, linked_RhoCases,
    linked_RhoDefault, linked_RhoTable, linked_PiIndex, linked_PiGate, linked_PiBlock,
    linked_PiSelect, linked_PiRotate, linked_PiStores, linked_PiBack⟩
  have chiCode : ChiSweep.Code witness := ⟨linkedFirstLane.block.clear.runtime, linked_ChiIndex,
    linked_ChiLow, linked_ChiHigh, linked_ChiCurrent, linked_ChiLeft, linked_ChiRight, linked_ChiTail⟩
  have iotaCode : IotaDispatch.Code witness linkedROM := ⟨linkedFirstLane.block.clear.runtime,
    linked_IotaLoad, linked_IotaSwitch, linked_IotaTable, linked_IotaCases, linked_IotaDefault⟩
  exact ⟨thetaCode, piCode, linked_ChiHead,
    linked_ChiHeadStores, chiCode, iotaCode, linked_IotaStores⟩

theorem linkedSqueeze : SqueezeFull.Code witness linkedROM :=
  ⟨linked_SqueezeSetup, ⟨linkedFirstLane.block.clear.runtime, linked_SqueezeRead, linked_SqueezeLast,
    linked_SqueezePack, linked_SqueezeTail⟩, ⟨linked_SqueezeCycle, linked_SqueezeFinish, linked_SqueezeResume,
    linked_roundsFrame, linked_roundsSetup, linkedRoundsBody, linked_roundsReturn⟩⟩

open LeanNative LeanKey.Fast in
theorem linkedPermutation {profile : ShortAbsorb.Profile} {localRam : RV32Memory.Writable} {regs : Frame.Regs}
    (layout : RoundsStack.Stack localRam regs) (permits : Wipe.Permits localRam)
    (safe : RhoTable.Protected localRam) (constants : IotaTable.Protected localRam)
    {dst : Region} {input : Buf} {origin : RV32Memory.Machine}
    (entry : FirstLane.Entry profile regs dst input origin) :
    ∃ steps final, RV32Memory.mappedRun witness linkedROM localRam steps origin = some final ∧
      Permutation.Linked regs dst (xorLanes profile.src profile.tag true 0 (LaneDispatch.state input) 0) final := by
  have stack := layout.prior
  obtain ⟨steps, mid, ran, read⟩ := EightBytes.dispatch linkedFirstLane linked_laneSweep
    localRam permits regs stack dst input entry linked_inputGate
    ⟨linked_second, linked_secondZero, linked_inputLoad⟩ linked_third ⟨linked_fourth, linked_fifth⟩
    ⟨linked_sixthGate, linked_sixthLoad, linked_sixthRestore⟩ linked_SeventhGate linked_SeventhLoad
    linked_EighthGate linked_EighthLoad
  obtain ⟨prepared, next, ready⟩ := PadValue.advance linked_PadHead stack read
  obtain ⟨packed, packing, result⟩ := PackValue.advance linked_PackBlock stack ready
  obtain ⟨combined, xorStep, computed⟩ := XorValue.advance linked_LaneXor stack result
  obtain ⟨written, stores, stored⟩ := WriteLane.advance linked_WriteLane linked_WriteShifts
    linkedFirstLane.block.clear.runtime permits stack computed
  have preparedRun := (RV32Memory.run_append ran 8).trans next
  have operands := (RV32Memory.run_append preparedRun 61).trans packing
  have lane := (RV32Memory.run_append operands 25).trans xorStep
  have writtenRun := (RV32Memory.run_append lane 86).trans stores
  have loopCode : Loop.Code witness := ⟨linked_LoopReadStart, linked_LoopByte, linked_LoopReadGate,
    ⟨linked_LoopInFirst, linked_LoopInMiddle, linked_LoopInLast, linked_LoopZero, linked_LoopPack,
      linked_LoopXor, linkedFirstLane.block.clear.runtime⟩, linked_LoopStores, linked_LoopBack⟩
  obtain ⟨done, absorbed, returned⟩ := Absorbed.advance linked_LoopGate linked_LoopSetup loopCode
    linked_LoopReturn permits stack stored
  have through := (RV32Memory.run_append writtenRun (14 + Loop.cost profile 1 + 17)).trans absorbed
  obtain ⟨rounds, call, args⟩ := Absorbed.call linked_roundsCall localRam returned
  have called := (RV32Memory.run_append through 3).trans call
  obtain ⟨entered, frame, ready⟩ := RoundsEntry.advance linked_roundsFrame stack args
  have pushed := (RV32Memory.run_append called 16).trans frame
  obtain ⟨cost, final, roundRun, done⟩ := Permutation.advance linked_roundsSetup linkedRoundsBody
    linked_roundsReturn safe constants permits layout ready
  have permuted := (RV32Memory.mapped_append (RV32Memory.lift_mapped pushed linkedROM) cost).trans roundRun
  exact ⟨_, final, permuted, done⟩

open LeanNative LeanKey.Fast in
theorem linkedShortSponge {profile : ShortAbsorb.Profile} {localRam narrow : RV32Memory.Writable} {regs : Frame.Regs}
    (space : SqueezeRestart.Space linkedROM localRam narrow regs)
    (permits : Wipe.Permits localRam) (safe : RhoTable.Protected localRam) (constants : IotaTable.Protected localRam)
    {dst : Region} {input : Buf} {origin : RV32Memory.Machine}
    (entry : FirstLane.Entry profile regs dst input origin) (positive : 0 < dst.len) :
    ∃ steps final, RV32Memory.mappedRun witness linkedROM localRam steps origin = some final ∧
      SqueezeLoop.Exit (SqueezeEntry.sp regs) (sponge profile.tag profile.src dst input) final := by
  obtain ⟨_, _, permuted, done⟩ := linkedPermutation space.stack.prior permits safe constants entry
  have short : profile.src.len < 136 := by cases profile <;> decide
  obtain ⟨cycles, exit, squeezed, result⟩ := SqueezeFull.linked linkedSqueeze permits space positive short done
  exact ⟨_, exit, (RV32Memory.mapped_append permuted cycles).trans squeezed, result⟩

open LeanNative in
theorem linkedSpace {regs : Frame.Regs} {lane : UInt32}
    (layout : SqueezeEntry.Stack (SqueezeSpace.window lane) regs) (position : LaneDispatch.sp regs = lane)
    (sites : SqueezeSpace.Site lane)
    (inc : ∀ addr, SqueezeSpace.window lane addr = true → Frame.sampleRam addr = true)
    (protectedBytes : ∀ addr, linkedROM addr ≠ none → Frame.sampleRam addr = false) :
    SqueezeRestart.Space linkedROM (SqueezeSpace.window lane) (SqueezeSpace.narrow lane) regs := by
  apply SqueezeSpace.layout layout position sites
  intro addr mapped
  apply Bool.eq_false_iff.mpr
  intro ok
  exact Bool.false_ne_true ((protectedBytes addr mapped).symm.trans (inc addr ok))

open LeanNative LeanKey.Fast LeanKey.Upstream _root_.Spec.Fast in
theorem linkedScoped (allowed localRam : RV32Memory.Writable) (regs : Frame.Regs)
    (layout : regs 2 = 0x611ffff0) (window : localRam = SpongeScope.inner)
    (outer : FirstBlock.Stack allowed regs) (outerPermits : Wipe.Permits allowed)
    {narrow : RV32Memory.Writable} (space : SqueezeRestart.Space linkedROM localRam narrow regs)
    (outside : SpongeScope.Outside localRam (SqueezeEntry.sp regs))
    (permits : Wipe.Permits localRam) (safe : RhoTable.Protected localRam) (constants : IotaTable.Protected localRam)
    (inc : ∀ addr, localRam addr = true → allowed addr = true)
    (protectedBytes : ∀ addr, linkedROM addr ≠ none → allowed addr = false) (data : RV32Memory.Bytes)
    (input : Buf) (rep : Frame.Represents data input) (ptr : regs 10 = Wipe.base) :
    ∃ steps final, RV32Memory.mappedRun witness linkedROM allowed steps ⟨⟨Frame.entry, regs⟩, data⟩ = some final ∧
      (Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        SpongeScope.Returned regs input final ∧ KeygenKeep.Saved regs data input final ∨
       ¬ Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        RefusalReturn regs data final) := by
  obtain ⟨prefixSteps, origin, prefixRun, decision⟩ := FirstBlock.dispatch linkedFirstLane.block allowed
    outerPermits regs outer data input rep ptr
  rcases decision with ⟨authorized, entry⟩ | denied
  · obtain ⟨_, _, inner, result⟩ := linkedShortSponge space permits safe constants (FirstLane.initial entry) (by decide)
    obtain ⟨out, full, resumed, frame, middle, before, memory, entered, kept, cleared, high, abi⟩ :=
      SpongeScope.resume linked_SpongeReturn outer outside inc
      protectedBytes entry inner result
    rw [window] at frame
    exact ⟨_, out, (RV32Memory.mapped_append (RV32Memory.lift_mapped prefixRun linkedROM) _).trans full,
      .inl ⟨authorized, resumed, KeygenKeep.first (origin := origin) (final := out) layout entered kept cleared high abi frame⟩⟩
  · exact ⟨prefixSteps, origin, RV32Memory.lift_mapped prefixRun linkedROM, .inr denied⟩

open LeanNative LeanKey.Fast LeanKey.Upstream _root_.Spec.Fast in
theorem linkedDispatch (regs : Frame.Regs) (top : regs 2 = 0x611ffff0) (data : RV32Memory.Bytes)
    (input : Buf) (rep : Frame.Represents data input) (ptr : regs 10 = Wipe.base) :
    ∃ steps final, RV32Memory.mappedRun witness linkedROM Frame.sampleRam steps ⟨⟨Frame.entry, regs⟩, data⟩ = some final ∧
      (Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        SignerEntry.Ready regs input final ∨
       ¬ Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        RefusalReturn regs data final) := by
  obtain ⟨layout, outside⟩ := SpongeScope.witness regs top
  obtain ⟨permits, safe, constants, inc⟩ := SpongeScope.region
  have protectedBytes : ∀ addr, linkedROM addr ≠ none → Frame.sampleRam addr = false := by
    intro addr mapped
    unfold linkedROM at mapped
    exact SpongeScope.rom _ (by rfl) addr mapped
  have position : LaneDispatch.sp regs = 0x611ffec0 := by
    simp [LaneDispatch.sp, XorFrame.sp, FirstLane.caller, SpongeFrame.pushed, SpongeFrame.sp,
      Address.caller, KeygenFrame.pushed, KeygenFrame.sp, FinishFrame.pushed, FinishFrame.sp, top]
  have first := linkedSpace layout position (.inl rfl) inc protectedBytes
  obtain ⟨steps, mid, ran, decision⟩ := linkedScoped Frame.sampleRam SpongeScope.inner regs top rfl
    (FirstBlock.stack_witness regs top) Frame.stack_witness.2.2.1 first outside permits safe
    constants inc protectedBytes data input rep ptr
  rcases decision with ⟨authorized, returned, saved⟩ | denied
  · have code : LeavesEntry.Code witness := ⟨linked_LeavesCall, linked_LeavesFrame, linked_LeavesSetup,
      linked_leavesAddress, linkedFirstBlock.keygen.address⟩
    obtain ⟨writable, rho, iota, widen⟩ := LeafSeed.region
    have second := linkedSpace LeafSeed.space.1 rfl (.inr (.inl rfl)) widen protectedBytes
    have short : LeafExpand.Short witness linkedROM := fun ready =>
      linkedShortSponge second writable rho iota ready (by decide)
    have inner : ChainLoop.InnerRun witness linkedROM := by
      intro outer index caller origin ready
      obtain ⟨can, safeRho, safeIota, inc⟩ := ChainLoop.region
      have third := linkedSpace ChainLoop.space.1 rfl (.inr (.inr (.inl rfl))) inc protectedBytes
      exact linkedShortSponge third can safeRho safeIota (ChainLoop.project ready) (by decide)
    have fullCode : ChainLoop.Code witness := ⟨linkedFirstBlock, linked_ChainWord, linked_ChainCall,
      linked_ChainBack, linked_ChainReturn, linked_SpongeReturn⟩
    have chain : WotsRepeat.Chain witness linkedROM := fun args =>
      ChainLoop.refines linked_ChainFrame linked_ChainSetup fullCode inner protectedBytes args
    have wots : WotsComplete.Code witness := ⟨linked_WotsFrame, linked_WotsMode, linked_WotsIndex,
      linked_WotsHead, linked_WotsSave, linked_WotsSpills, linked_WotsPointers, linked_WotsLast,
      linked_WotsInvoke, ⟨linked_BackHead, linked_BackSlots, linked_BackRegs, linked_BackLast⟩,
      ⟨linked_NextSetup, ⟨linked_NextIndex, linked_GuardHead, linked_Guards, linked_GuardTail, linked_NextCall⟩,
        linked_WotsExit, linked_WotsPop⟩, linked_WotsPut⟩
    have publicChains : LeafValues.Chains witness linkedROM regs := fun entry =>
      WotsComplete.call wots linkedFirstBlock.clear.runtime chain top entry
    have loop : FullLoop.Code witness := ⟨linked_LoopReadStart, linked_LoopByte, linked_LoopReadGate,
      linked_FullFirst, linked_FullLast, linked_FullPack, linked_LoopXor, linked_LoopStores,
      linked_LoopBack, linkedFirstBlock.clear.runtime⟩
    have block : FullBlock.Code witness := ⟨WholeState.Code.ofFirst linkedFirstLane linked_laneSweep,
      linked_inputGate, linked_WholeHead, linked_WholeRead 0, ⟨linked_WholeEarly, linked_WholeLate,
      linked_WholeXor, linked_LaneXor, linkedFirstBlock.clear.runtime⟩, linked_WriteLane, linked_WriteShifts,
      linked_LoopGate, linked_LoopSetup, loop, linked_LoopReturn⟩
    have residual : ResidualReturn.Code witness := ⟨⟨⟨block.state,
      ⟨linked_inputGate, linked_inputLoad, linked_second.1, linked_third.1, linked_third.2.2.1,
        linked_fourth.1, linked_fifth.1⟩,
      ⟨linked_sixthGate, linked_sixthLoad, linked_sixthRestore, linked_SeventhGate, linked_SeventhLoad,
        linked_EighthGate, linked_EighthLoad⟩, linked_PadHead, linked_PackBlock, loop.runtime⟩,
      linked_LaneXor, block.write, block.shifts⟩, block.gate, block.setup,
      ⟨loop.header, loop.loads, loop.gate, ⟨linked_LoopInFirst, linked_LoopInMiddle, linked_LoopInLast,
        linked_LoopZero, linked_LoopPack, loop.xorBlock, loop.runtime⟩, loop.stores, loop.back⟩, block.ret⟩
    have digest : LeafBody.Digest witness linkedROM := fun entry =>
      LeafDigest.run linkedFirstBlock.clear linked_WholeGate linked_WholeInvoke ⟨block, linked_WholeRoundsCode,
        linkedSqueeze.restart, linked_WholeBackCode, linked_WholeInvoke, linked_WholeFinalCode⟩ residual
        linked_roundsCall linkedSqueeze linked_SpongeReturn second protectedBytes entry
    have body : LeavesLoop.Body witness linkedROM := LeafBody.run code
      ⟨linked_LeafCopies, linked_LeafSeedSponge, linkedFirstBlock⟩ short
      linked_SpongeReturn protectedBytes linked_LeafSecondAddress linked_LeafWotsChains top publicChains
      ⟨linked_LeafThirdAddress, linkedFirstBlock.keygen.address, linked_LeafPublicCopies, linked_LeafHashCall⟩ digest
    obtain ⟨cost, final, leaves, result, leafHigh, leafLive⟩ := LeavesAll.run code linked_LeavesBack linked_LeavesPop body top returned
    obtain ⟨next, setup, ready, setupHigh⟩ := LevelsEntry.advance linked_LevelsCall linked_LevelsFrame top result
    have constructed := (RV32Memory.mapped_append ran cost).trans leaves
    have entered := (RV32Memory.mapped_append constructed 28).trans (RV32Memory.lift_mapped setup linkedROM)
    have parent : ParentHash.Short witness linkedROM := by
      intro dst buf origin size entry
      obtain ⟨can, safeRho, safeIota, widen⟩ := ParentHash.region
      have fourth := linkedSpace ParentHash.space.1 rfl (.inr (.inr (.inr rfl))) widen protectedBytes
      exact linkedShortSponge fourth can safeRho safeIota entry (by rw [size]; decide)
    have levelCode : LevelStep.Code witness := ⟨linked_LevelsAddressCall, linkedFirstBlock.keygen.address,
      linked_ParentSetup, ⟨linked_ParentIndex, linked_ParentCopies, linked_ParentHash, linkedFirstBlock,
        linked_SpongeReturn, linked_ParentResume, linked_ParentBack⟩, linked_LevelsBack⟩
    obtain ⟨extra, out, levels, finished, levelHigh, levelLive⟩ := LevelsAll.run linked_LevelsSetup levelCode parent protectedBytes
      linked_RootCopy linked_LevelsPop top ready
    have caller : KeygenKeep.Saved regs data input out :=
      saved.next (leafHigh.trans (setupHigh.trans levelHigh)) (leafLive.trans levelLive)
    have extendCode : ExtendStep.Code witness := ⟨⟨linked_ExtendAddr, linked_ExtendSeed, linked_ExtendShake,
      linkedFirstBlock, linked_SpongeReturn⟩, linked_ExtendAddress, linked_ExtendPairs, linked_ExtendHash⟩
    have expand : ExtendSponge.Short witness linkedROM := by
      intro profile dst buf origin positive entry
      have space := linkedSpace (SpongeScope.witness ExtendSponge.layout rfl).1 rfl (.inl rfl) inc protectedBytes
      exact linkedShortSponge space permits safe constants entry positive
    obtain ⟨fuel, complete, extension, done⟩ := ExtendAll.run extendCode expand protectedBytes linked_ExtendExit top finished caller
    have root := (RV32Memory.mapped_append entered extra).trans levels
    have keygen := (RV32Memory.mapped_append root fuel).trans extension
    obtain ⟨start, call, signer⟩ := SignerEntry.advance linked_flag linkedFirstBlock.clear.runtime linked_sign.1 top done
    exact ⟨_, start, (RV32Memory.mapped_append keygen 17).trans (RV32Memory.lift_mapped call linkedROM),
      .inl ⟨authorized, signer⟩⟩
  · exact ⟨steps, mid, ran, .inr denied⟩
open LeanNative LeanKey.Fast in
theorem linkedOutside {profile : ShortAbsorb.Profile} {allowed : RV32Memory.Writable} {regs : Frame.Regs}
    (stack : EightBytes.Stack allowed regs) {input : Buf} {lane : UInt32} {mid : RV32Memory.Machine}
    (ready : LoopRead.Ready profile (LaneDispatch.sp regs) lane input mid) (active : lane < 17)
    (late : profile.src.len ≤ 8 * lane) :
    ∃ final, RV32Memory.run witness allowed 32 mid = some final ∧
      LoopOutside.RawFor profile.src (LaneDispatch.sp regs) lane input final :=
  ⟨_, LoopOutside.run linked_LoopZero stack ready active late⟩
example (regs : Frame.Regs) (top : regs 2 = 0x611ffff0) : RoundsStack.Stack Frame.sampleRam regs :=
  RoundsStack.stack_witness regs top
open LeanNative in
theorem linkedRho (regs : Frame.Regs) (data : RV32Memory.Bytes) (i : Fin 22)
    (lane : regs 18 = (i.val + 1).toUInt32)
    (access : RV32Memory.wordAllowed Frame.sampleRam (regs 2 + 20) = true)
    (base : RV32Word.load data (regs 2 + 20) = 0x60074354) :
    RV32Memory.mappedRun witness linkedROM Frame.sampleRam (3 + (3 + (3 + RhoCases.steps i)))
      ⟨⟨0x600635d6, regs⟩, data⟩ = some ⟨⟨0x60063660,
        RhoCases.registers (RhoSwitch.jumped regs (RhoCases.target i)) i⟩, data⟩ :=
  RhoTable.indexed linked_RhoSwitch linked_RhoCases linked_RhoTable (by decide +kernel)
    regs data i lane access base
open LeanNative in
theorem linkedRhoDefault (regs : Frame.Regs) (data : RV32Memory.Bytes)
    (last : regs 18 = 23 ∨ regs 18 = 24) (offset : regs 21 = 8 * (regs 18 - 1)) :
    RV32Memory.mappedRun witness linkedROM Frame.sampleRam (3 + (if regs 18 = 23 then 3 else 5))
      ⟨⟨0x600635d6, regs⟩, data⟩ = some ⟨⟨0x60063660,
        RhoDefault.registers (RhoSwitch.temps regs (regs 18 - 1) 21) (regs 18)⟩, data⟩ :=
  RhoTable.fallback linkedROM Frame.sampleRam linked_RhoSwitch linked_RhoDefault regs data last offset
#print axioms linkedRho
#print axioms linkedRhoDefault
#print axioms linkedFirstBlock
#print axioms linkedFirstLane
#print axioms linkedStateRead
#print axioms linkedInputRead
#print axioms linkedDispatch
#print axioms linkedScoped
#print axioms linkedPermutation
#print axioms linkedShortSponge
#print axioms linkedSpace
#print axioms linkedOutside
#print axioms linked_LoopXor
#print axioms linked_LoopBack
'''
    output = check_source(env, source, mutant)
    if not mutant:
        check_axioms(output, ['simultaneous', 'linked_laneSweep'])
    if bridge:
        check_axioms(output, ['linkedFirstBlock', 'linkedFirstLane', 'linkedStateRead',
                              'linkedInputRead', 'linkedDispatch', 'linkedScoped', 'linkedPermutation', 'linkedShortSponge', 'linkedSpace', 'linkedOutside', 'linked_LoopXor',
                              'linked_LoopBack', 'linkedRhoLayout', 'linkedRho', 'linkedRhoDefault'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('elf', nargs='?', default=DEFAULT, type=Path)
    parser.add_argument('--bridge', action='store_true', help='use the freshly built upstream bridge in LEAN_PATH')
    args = parser.parse_args()
    digest, pc, offset, code = extract(args.elf, 'l_LeanKey_Fast_Journal_acknowledge', 56)
    print(f'ELF SHA256 {digest} PC={pc:#x} file={offset:#x} bytes={code.hex()}')
    other, base, start, body = extract(args.elf, 'l_LeanKey_Fast_completeDemo', 226)
    if other != digest:
        raise SystemExit('ELF changed between symbol extractions')
    inline_pc = base + 0x8e
    inline_code = body[0x8e:0xd0]
    print(f'Inline PC={inline_pc:#x} file={start + 0x8e:#x} bytes={inline_code.hex()}')
    coherent_pc = base + 8
    if coherent_pc != 0x60074160:
        raise SystemExit('unexpected completeDemo coherent block address')
    coherent_code = body[8:48]
    print(f'Coherent PC={coherent_pc:#x} file={start + 8:#x} bytes={coherent_code.hex()}')
    box_digest, box_pc, box_offset, box_code = extract(args.elf, 'lean_native_rt_box', 10)
    if box_digest != digest:
        raise SystemExit('ELF changed between symbol extractions')
    wipe_pc = 0x60074188
    wipe_code = body[wipe_pc - base:0x600741dc - base]
    finish_digest, finish_pc, finish_offset, finish_body = extract(
        args.elf, 'l_LeanKey_Fast_finishDemo', 1468)
    if finish_digest != digest:
        raise SystemExit('ELF changed between symbol extractions')
    keygen_digest, keygen_pc, _, keygen_body = extract(args.elf, 'l_LeanKey_Fast_keygenF', 0x31da)
    if keygen_digest != digest or keygen_pc != 0x60070830:
        raise SystemExit('unexpected keygenF mapping or ELF changed between extractions')
    sponge_digest, sponge_pc, _, sponge_body = extract(args.elf, 'l_LeanKey_Fast_sponge', 0xba0, binding='LOCAL')
    if sponge_digest != digest or sponge_pc != 0x60064dd6:
        raise SystemExit('unexpected sponge mapping or ELF changed between extractions')
    sponge_prefix = sponge_body[:0x60065974 - sponge_pc]
    rounds_digest, rounds_pc, _, rounds_body = extract(args.elf, 'l_LeanKey_Fast_roundsF', 0x1ca0, binding='LOCAL')
    if rounds_digest != digest or rounds_pc != 0x6006244e:
        raise SystemExit('unexpected roundsF mapping or ELF changed between extractions')
    xor_digest, xor_pc, _, xor_body = extract(args.elf, 'l_LeanKey_Fast_xorLanes', 0xce8, binding='LOCAL')
    if xor_digest != digest or xor_pc != 0x600640ee:
        raise SystemExit('unexpected xorLanes mapping or ELF changed between extractions')
    memset_digest, memset_pc, _, memset_code = extract(args.elf, '__wrap_memset', 42)
    if memset_digest != digest or memset_pc != 0x6007423a:
        raise SystemExit('unexpected __wrap_memset mapping or ELF changed between extractions')
    if finish_pc != 0x60073a9c:
        raise SystemExit('unexpected finishDemo mapping')
    finish_code = finish_body
    seal_digest, seal_pc, _, seal_code = extract(args.elf, 'l_LeanKey_Fast_sealReply', 214)
    if seal_digest != digest:
        raise SystemExit('ELF changed while extracting sealReply')
    addr_digest, address_pc, _, address = extract(args.elf, 'l_LeanKey_Fast_address', 1042, binding='LOCAL')
    sign_digest, sign_pc, _, _ = extract(args.elf, 'l_LeanKey_Fast_signF', 24566)
    if addr_digest != digest or sign_digest != digest:
        raise SystemExit('ELF changed while extracting address or signF')
    leaves_digest, leaves_pc, _, leaves_code = extract(args.elf, 'l_LeanKey_Fast_leavesF', 0xa18, binding='LOCAL')
    if leaves_digest != digest or leaves_pc != 0x60069e22:
        raise SystemExit('unexpected leavesF mapping or ELF changed between extractions')
    wots_digest, wots_pc, _, wots_code = extract(args.elf, 'l_LeanKey_Fast_wotsChains', 0xd1c, binding='LOCAL')
    if wots_digest != digest or wots_pc != 0x600660ce:
        raise SystemExit('unexpected wotsChains mapping or ELF changed between extractions')
    chain_digest, chain_pc, _, chain_code = extract(args.elf, 'l_LeanKey_Fast_chainF___redArg', 0xf6)
    if chain_digest != digest or chain_pc != 0x60065976:
        raise SystemExit('unexpected chainF mapping or ELF changed between extractions')
    levels_digest, levels_pc, _, levels_code = extract(args.elf, 'l_LeanKey_Fast_levelsF', 0x858, binding='LOCAL')
    if levels_digest != digest or levels_pc != 0x600695ca:
        raise SystemExit('unexpected levelsF mapping or ELF changed between extractions')
    xor_prefix = xor_body[:0x60064dd4 - xor_pc]
    rounds_prefix = rounds_body[:PERMUTATION_RANGES[-1][1] - rounds_pc]
    rom_digest, rom_pc, rom_offset, round_tables = extract_readonly(args.elf, 0x60074354, 176)
    if rom_digest != digest:
        raise SystemExit('ELF changed while extracting round tables')
    print(f'Round tables PC={rom_pc:#x} file={rom_offset:#x} bytes={round_tables.hex()}')
    keygen = dict(xor_pc=xor_pc, xor_code=xor_prefix, rounds_pc=rounds_pc, rounds_code=rounds_prefix,
                  round_tables=round_tables, leaves_pc=leaves_pc, leaves_code=leaves_code,
                  levels_pc=levels_pc, levels_code=levels_code,
                  wots_pc=wots_pc, wots_code=wots_code,
                  chain_pc=chain_pc, chain_code=chain_code,
                  keygen_pc=keygen_pc, keygen_code=keygen_body, address_pc=address_pc,
                  address_code=address, seal_pc=seal_pc, seal_code=seal_code, sign_pc=sign_pc,
                  sponge_pc=sponge_pc, sponge_code=sponge_prefix, memset_pc=memset_pc, memset_code=memset_code)
    print(f'Finish PC={finish_pc:#x} file={finish_offset:#x} bytes={finish_code.hex()}')
    print(f'Box PC={box_pc:#x} file={box_offset:#x} bytes={box_code.hex()}')
    print(f'Wipe PC={wipe_pc:#x} file={start + wipe_pc - base:#x} bytes={wipe_code.hex()}')
    native = ROOT.parent / 'lean-native'
    if args.bridge:
        bind_frame(os.environ.copy(), base, body, box_pc, box_code, finish_pc, finish_code,
                   bridge=True, **keygen)
        return
    for repo, module in [(native, 'LeanNative.Semantics.RV32Block'), (native, 'LeanNative.Semantics.RV32Spill'),
                         (ROOT, 'Spec.Fast.Journal'), (ROOT, 'LeanKey.Keccak')]:
        subprocess.run(['lake', 'build', module], cwd=repo, check=True,
                       env=dict(os.environ, LEAN_NUM_THREADS='2'))
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        (folder / 'verification').mkdir()
        paths = [folder, ROOT / '.lake/build/lib/lean', native / '.lake/build/lib/lean']
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
        for module in ['RV32Target', 'AcknowledgeValue', 'RV32Preserved', 'RV32Acknowledge',
                       'RV32Coherent', 'RV32Wipe', 'RV32Frame', 'RV32FinishFrame',
                       'RV32Admission', 'RV32BoxCall', 'RV32Ticket', 'RV32MessageBlock',
                       'RV32Clear', 'RV32FinishReturn', 'RV32RejectEdges', 'RV32Reject', 'RV32KeygenCall',
                       'RV32KeygenFrame', 'RV32KeygenInit', 'RV32CryptoReject', 'RV32CryptoFlag',
                       'RV32SignCall', 'RV32SealCall', 'RV32SealFrame', 'RV32SealRange', 'RV32SealStart',
                       'RV32SealPrefix', 'RV32SealMiddle', 'RV32SealSuffix', 'RV32TreeStore', *PREFIX_MODULES]:
            build(env, folder, module)
        bind(env, pc, code, inline_pc, inline_code)
        bind_coherent(env, coherent_pc, coherent_code)
        bind_wipe(env, box_pc, box_code, wipe_pc, wipe_code)
        bind_frame(env, base, body, box_pc, box_code, finish_pc, finish_code, **keygen)
        for index in range(0, len(round_tables), 4):
            table = 'RhoTable' if index < 88 else 'IotaTable'
            altered = bytearray(round_tables)
            altered[index] ^= 2
            bind_frame(env, base, body, box_pc, box_code, finish_pc, finish_code, mutant=True,
                       extended_mutant=table, **(keygen | dict(round_tables=altered)))
            print(f'PASS rejected changed {table} target at {rom_pc + index:#x}')
        for begin, end, certificate in PERMUTATION_RANGES:
            cursor = begin
            while cursor < end:
                index = cursor - rounds_pc
                altered = bytearray(rounds_prefix)
                altered[index] ^= 1
                bind_frame(env, base, body, box_pc, box_code, finish_pc, finish_code, mutant=True,
                           extended_mutant=certificate, **(keygen | dict(rounds_code=altered)))
                print(f'PASS rejected changed {certificate} byte at {cursor:#x}')
                cursor += 4 if rounds_prefix[index] & 3 == 3 else 2
            if cursor != end:
                raise ValueError(f'bad instruction boundary for {certificate}')
        input_mutants = []
        for start, end, certificate in [(0x60064212, 0x60064224, 'inputGate'),
                                        (0x60064224, 0x6006424a, 'inputLoad'),
                                        (0x60064368, 0x6006436a, 'inputZero'),
                                        (0x600642ba, 0x600642c6, 'sixthGate'),
                                        (0x600643e2, 0x6006440a, 'sixthLoad'),
                                        (0x6006440a, 0x6006440c, 'sixthRestore'),
                                        (0x6006440c, 0x60064418, 'SeventhGate'),
                                        (0x60064418, 0x60064448, 'SeventhLoad'),
                                        (0x6006444a, 0x60064456, 'EighthGate'),
                                        (0x60064456, 0x60064492, 'EighthLoad'),
                                        (0x60064494, 0x600644ac, 'PadHead'),
                                        (0x600644ac, 0x60064554, 'PackBlock'),
                                        (0x60064554, 0x60064556, 'LaneXor'),
                                        (0x60064686, 0x600646ba, 'LaneXor'),
                                        (0x600646ba, 0x600646cc, 'WriteLane'),
                                        (0x600646cc, 0x600646d4, 'WriteShifts'),
                                        (0x600646d4, 0x600646e6, 'WriteLane'),
                                        (0x600646e6, 0x600646ee, 'WriteShifts'),
                                        (0x600646ee, 0x60064700, 'WriteLane'),
                                        (0x60064700, 0x60064706, 'WriteShifts'),
                                        (0x60064706, 0x60064760, 'WriteLane'),
                                        (0x60064760, 0x6006476c, 'LoopGate'),
                                        (0x60064772, 0x60064792, 'LoopSetup'),
                                        (0x60064942, 0x6006495c, 'LoopReadStart'),
                                        (0x6006495c, 0x600649da, 'LoopByte'),
                                        (0x600649da, 0x600649e8, 'LoopReadGate'),
                                        (0x6006485c, 0x60064892, 'LoopXor'),
                                        (0x600649e8, 0x600649ec, 'LoopZero'),
                                        (0x60064bb0, 0x60064bba, 'LoopZero'),
                                        (0x60064a1a, 0x60064a24, 'LoopZero'),
                                        (0x60064bea, 0x60064bf4, 'LoopZero'),
                                        (0x60064a54, 0x60064a60, 'LoopZero'),
                                        (0x60064c24, 0x60064c32, 'LoopZero'),
                                        (0x60064a94, 0x60064aa0, 'LoopZero'),
                                        (0x60064c62, 0x60064c6c, 'LoopZero'),
                                        (0x60064792, 0x6006479c, 'LoopZero'),
                                        (0x600649e8, 0x60064a1a, 'LoopInFirst'),
                                        (0x60064bba, 0x60064bea, 'LoopInFirst'),
                                        (0x60064a24, 0x60064a54, 'LoopInMiddle'),
                                        (0x60064bf4, 0x60064c24, 'LoopInMiddle'),
                                        (0x60064a60, 0x60064a94, 'LoopInMiddle'),
                                        (0x60064c32, 0x60064c62, 'LoopInLast'),
                                        (0x60064aa0, 0x60064ad4, 'LoopInLast'),
                                        (0x60064c6c, 0x60064ca0, 'LoopInLast'),
                                        (0x6006479c, 0x6006485c, 'LoopPack'),
                                        (0x60064928, 0x60064942, 'LoopBack'),
                                        (0x60064892, 0x60064928, 'LoopStores'),
                                        (0x60064db2, 0x60064dd4, 'LoopReturn')]:
            instruction_pc = start
            while instruction_pc < end:
                input_mutants.append((instruction_pc, certificate))
                opcode = xor_prefix[instruction_pc - xor_pc]
                instruction_pc += 4 if opcode & 3 == 3 else 2
        for changed_pc, certificate in [
            (0x600640ee, 'xorFrame'), (0x60064108, 'xorFrame'),
            (0x60064110, 'xorSetup'), (0x60064126, 'xorSetup'),
            (0x60064132, 'xorSetup'), (0x60064136, 'xorSetup'),
            (0x60064138, 'xorIndex'), (0x6006413c, 'xorIndex'),
            (0x6006413e, 'xorLoads'), (0x60064140, 'xorLoads'), (0x60064144, 'xorLoads'),
            (0x60064160, 'xorLoads'), (0x6006417c, 'xorLoads'), (0x60064198, 'xorLoads'),
            (0x600641b4, 'xorLoads'), (0x600641d2, 'xorLoads'), (0x600641f0, 'xorLoads'),
            (0x6006420c, 'xorLoads'), (0x60064210, 'xorLoads'),
            (0x60064146, 'laneSweep'), (0x6006414a, 'laneSweep'),
            (0x6006414e, 'laneSweep'), (0x60064152, 'laneSweep'),
            (0x60064156, 'laneSweep'), (0x6006415a, 'laneSweep'),
            (0x60064166, 'laneSweep'), (0x60064178, 'laneSweep'),
            (0x600641ce, 'laneSweep'), (0x600641ec, 'laneSweep'),
            (0x600641f6, 'laneSweep'), (0x60064208, 'laneSweep'),
            *input_mutants,
            (0x6006424a, 'second'), (0x6006424c, 'second'), (0x60064250, 'secondZero'),
            (0x6006436a, 'second'), (0x6006436c, 'second'),
            (0x6006427c, 'inputLoad'), (0x600642b6, 'inputLoad'),
            (0x60064392, 'inputLoad'), (0x600643ca, 'inputLoad'),
            (0x60064396, 'third'), (0x60064398, 'third'), (0x6006439a, 'third'),
            (0x60064252, 'third'), (0x60064254, 'third'), (0x60064256, 'third'),
            (0x60064280, 'third'), (0x6006439e, 'third'),
            (0x60064282, 'fourth'), (0x60064286, 'fourth'), (0x6006428a, 'fourth'),
            (0x600643a0, 'fourth'), (0x600643a4, 'fourth'),
            (0x600643ce, 'fifth'), (0x600643d0, 'fifth'), (0x600643d2, 'fifth'),
            (0x600643d6, 'fifth'), (0x6006428c, 'fifth'), (0x6006428e, 'fifth'),
            (0x60064290, 'fifth'),
            (0x6006577c, 'blockTest'), (0x60065780, 'blockTest'),
            (0x600657ca, 'shortBlock'), (0x600657d6, 'shortBlock'), (0x600657df, 'shortBlock'),
            (0x600657e0, 'roundsCall'), (0x600657e2, 'roundsCall'), (0x600657e6, 'roundsCall'),
            (0x60064dd6, 'spongeFrame'), (0x60064df0, 'spongeFrame'),
            (0x60064df4, 'spongeSetup'), (0x60064e12, 'spongeSetup'),
            (0x60064e16, 'box0'), (0x60064e16 + 12 * 99 + 6, 'box99'),
            (0x60065768, 'box198'), (0x6006576c, 'memsetCall'),
            (0x6006576e, 'memsetCall'), (0x60065770, 'memsetCall'), (0x60065779, 'memsetCall'),
            (0x60074248, 'memset'), (0x6007424e, 'memset'), (0x60074254, 'memset'),
            (0x60074256, 'memset'), (0x6007425c, 'memset'), (0x6007425e, 'memset'),
            (0x60074260, 'memset'), (0x60074263, 'memset'),
        ]:
            gate_mutant = certificate.startswith(('input', 'second', 'sixth')) or certificate in (
                'third', 'fourth', 'fifth', *TAIL_MODULES)
            if certificate.startswith('xor') or certificate == 'laneSweep' or gate_mutant:
                altered = bytearray(xor_prefix)
                altered[changed_pc - xor_pc] ^= 1 if gate_mutant else 0x10
                mutation = dict(xor_code=altered)
            elif certificate == 'memset':
                altered = bytearray(memset_code)
                altered[changed_pc - memset_pc] ^= 0x10
                mutation = dict(memset_code=altered)
            else:
                altered = bytearray(sponge_prefix)
                altered[changed_pc - sponge_pc] ^= 0x10
                mutation = dict(sponge_code=altered)
            bind_frame(env, base, body, box_pc, box_code, finish_pc, finish_code, mutant=True,
                       extended_mutant=certificate, **(keygen | mutation))
            print(f'PASS rejected changed {certificate} byte at {changed_pc:#x}')
        for pc_changed, certificate in [
            (0x60065a6c, 'addressHeader'), (0x60065a7e, 'addressHeader'),
            (0x60065a84, 'addressSetup'), (0x60065aa2, 'addressSetup'),
            (0x60065aa8, 'copy0'), (0x60065ab8, 'copy0'),
            (0x60065bc2, 'copy8'), (0x60065cd8, 'copy17'),
            (0x60065cf8, 'layer'), (0x60065d80, 'kind'),
            (0x60065d85, 'leaf'), (0x60065df4, 'word2'), (0x60065e64, 'word3'),
            (0x60065e66, 'addressFooter'), (0x60065e7a, 'addressFooter'),
            (0x60065e7d, 'addressTrap'),
        ]:
            altered = bytearray(address)
            altered[pc_changed - address_pc] ^= 0x10
            bind_frame(env, base, body, box_pc, box_code, finish_pc, finish_code, mutant=True,
                       extended_mutant=certificate, **(keygen | dict(address_code=altered)))
            print(f'PASS rejected changed {certificate} byte at {pc_changed:#x}')
        for index in [2, 34, 74]:
            altered = bytearray(address)
            altered[0x2ba + index] ^= 0x10
            bind_frame(env, base, body, box_pc, box_code, finish_pc, finish_code, mutant=True,
                       extended_mutant='tree', **(keygen | dict(address_code=altered)))
            print(f'PASS rejected changed tree field byte at +{index}')
        for label, address, certificate in [
            ('stack allocation', 0x60065fbc, 'sealHeader'),
            ('flag load', 0x60065fe6, 'sealStart'),
            ('prefix loop branch', 0x60066016, 'sealPrefix'),
            ('flag branch', 0x6006601a, 'sealMiddle'),
            ('first suffix store', 0x60066042, 'sealMiddle'),
            ('suffix shift', 0x6006605e, 'sealSuffix'),
            ('saved link restore', 0x60066080, 'sealFooter'),
            ('trap encoding', 0x60066091, 'sealTrap'),
        ]:
            altered = bytearray(seal_code)
            altered[address - seal_pc] ^= 0x10
            bind_frame(env, base, body, box_pc, box_code, finish_pc, finish_code, mutant=True,
                       extended_mutant=certificate, **(keygen | dict(seal_code=altered)))
            print(f'PASS rejected changed seal {label} byte at {address:#x}')
        for index in [1, 8, 10, 32, 42, 64]:
            altered = bytearray(keygen_body)
            altered[index] ^= 0x10
            bind_frame(env, base, body, box_pc, box_code, finish_pc, finish_code, mutant=True,
                       extended_mutant='frame' if index < 10 else 'init', **(keygen | dict(keygen_code=altered)))
            print(f'PASS rejected changed keygen byte at +{index}')
        for label, changed_pc, certificate in [
            ('domain character', 0x60070880, 'domain'),
            ('domain padding store', 0x600709a4, 'domain'),
            ('domain length', 0x600709b6, 'domain'),
            ('first seed load', 0x600709ca, 'seed0'),
            ('middle seed call', 0x60070bd6, 'seed16'),
            ('final seed store', 0x60070dba, 'seed31'),
            ('SHAKE suffix', 0x60070dbc, 'shake'),
            ('SHAKE input offset', 0x60070dc0, 'shake'),
            ('SHAKE input length', 0x60070dc4, 'shake'),
            ('SHAKE output offset', 0x60070dc8, 'shake'),
            ('SHAKE output length', 0x60070dcc, 'shake'),
            ('SHAKE call target', 0x60070dd7, 'shake'),
        ]:
            altered = bytearray(keygen_body)
            altered[changed_pc - keygen_pc] ^= 0x10
            bind_frame(env, base, body, box_pc, box_code, finish_pc, finish_code, mutant=True,
                       extended_mutant=certificate, **(keygen | dict(keygen_code=altered)))
            print(f'PASS rejected changed {label} byte at {changed_pc:#x}')
        for index in [3, 0x84, 0xd4, 0xde]:
            altered = bytearray(body)
            altered[index] ^= 0x10
            bind_frame(env, base, altered, box_pc, box_code, finish_pc, finish_code[:38], mutant=True, **keygen)
            print(f'PASS rejected changed frame byte at +{index}')
        for index in range(38):
            altered = bytearray(finish_code[:38])
            altered[index] ^= 0x10
            bind_frame(env, base, body, box_pc, box_code, finish_pc, altered, mutant=True, **keygen)
            block = 'prologue' if index < 12 else 'scalar gate'
            print(f'PASS rejected changed finish {block} byte at +{index}')
        for label, address, certificate in [
            ('message header', 0x60073ac2, 'header'),
            ('message load', 0x60073ade, 'message0'),
            ('message branch', 0x60073ae6, 'message0'),
            ('message immediate', 0x60073ae4, 'message0'),
            ('middle runtime call', 0x60073c96, 'message16'),
            ('final message load', 0x60073eb2, 'message35'),
            ('final mismatch branch', 0x60073eba, 'message35'),
            ('ticket', 0x60073ebe, 'ticket'),
            ('keygen argument', 0x60073ecc, 'keygen'),
            ('keygen destination', 0x60073ed4, 'keygen'),
            ('first crypto clear store', 0x60073efe, 'crypto'),
            ('first crypto exit jump', 0x60073f24, 'crypto'),
            ('second crypto clear store', 0x60074014, 'crypto'),
            ('second crypto exit jump', 0x6007403a, 'crypto'),
            ('keygen flag load', 0x60073ee8, 'flag'),
            ('sign flag branch', 0x60074002, 'flag'),
            ('sign call destination', 0x60073fea, 'sign'),
            ('seal tail destination', 0x60074056, 'seal'),
            ('scalar pointer branch', 0x60073f3a, 'scalarTail'),
            ('message refusal call', 0x60073f48, 'call60073f40'),
            ('first clear store', 0x60073f50, 'common'),
            ('clear loop branch', 0x60073f72, 'common'),
            ('ticket clear store', 0x60073fce, 'stale'),
            ('ticket jump back', 0x60073fd8, 'jump'),
            ('refusal flag', 0x60073f88, 'suffixTail'),
            ('saved link offset', 0x60073f94, 'restore'),
            ('stack adjustment', 0x60073f9e, 'restore'),
            ('return register', 0x60073fa1, 'restore'),
        ]:
            altered = bytearray(finish_code)
            altered[address - finish_pc] ^= 0x10
            bind_frame(env, base, body, box_pc, box_code, finish_pc, altered,
                       mutant=True, extended_mutant=certificate, **keygen)
            print(f'PASS rejected changed {label} byte at {address:#x}')
        flipped = bytearray(box_code)
        flipped[3] ^= 0x20
        bind_wipe(env, box_pc, flipped, wipe_pc, wipe_code, mutant=True)
        print('PASS rejected inverted runtime trap branch')
        for label, index in [('call', 0x60074192 - wipe_pc), ('store', 0x600741ba - wipe_pc)]:
            altered = bytearray(wipe_code)
            altered[index] ^= 0x10
            bind_wipe(env, box_pc, box_code, wipe_pc, altered, mutant=True)
            print(f'PASS rejected changed wipe {label} byte at +{index}')
        for index in [0, 20, 39]:
            altered = bytearray(coherent_code)
            altered[index] ^= 0x10
            bind_coherent(env, coherent_pc, altered, mutant=True)
            print(f'PASS rejected changed coherent byte at +{index}')
        for index, mask in [(3, 0x10), (21, 0x10), (28, 0x40), (44, 0x40), (55, 0x10)]:
            altered = bytearray(code)
            altered[index] ^= mask
            bind(env, pc, altered, inline_pc, inline_code, mutant=True)
            print(f'PASS rejected changed byte at +{index}')
        for index in [12, 42, 58]:
            altered = bytearray(inline_code)
            altered[index] ^= 0x10
            bind(env, pc, code, inline_pc, altered, mutant=True)
            print(f'PASS rejected changed inline byte at +{index}')


if __name__ == '__main__':
    main()
