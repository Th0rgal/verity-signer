"""Bind acknowledgement, snapshots, refusal wipe, and finish admission to the linked RAM fixture."""

import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from validate_rv32_target import DEFAULT, ROOT, extract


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


def bind_frame(env, base, body, box_pc, box_code, finish_pc, finish_code, mutant=False):
    source = f'''import verification.RV32Frame
import verification.RV32FinishFrame
import verification.RV32Admission
open LeanKey.Machine LeanNative.RV32Leaf
def linkedBody : List UInt8 := {list(body)}
def linkedFinish : List UInt8 := {list(finish_code)}
def witness : Fetch := fun addr =>
  if {finish_pc} ≤ addr ∧ addr < {finish_pc + len(finish_code)} then
    linkedFinish[(addr - {finish_pc}).toNat]?
  else if addr < {base} then ({list(box_code)} : List UInt8)[(addr - {box_pc}).toNat]?
  else linkedBody[(addr - {base}).toNat]?
theorem linkedFrame : Frame.entry = {base} ∧ Frame.finishPC = {finish_pc} ∧
    Frame.header ++ Coherent.image ++ Wipe.image ++ Frame.restore ++ Frame.ret ++
      inlineBytes ++ Frame.restore ++ Frame.tailJump ++ [0, 0] = linkedBody := by decide +kernel
theorem linkedFinishFrame : Frame.finishPC = {finish_pc} ∧
    FinishFrame.header = {list(finish_code[:12])} := by decide +kernel
theorem linkedAdmission : Admission.entry = {finish_pc + 12} ∧
    Admission.image = {list(finish_code[12:])} := by decide +kernel
'''
    if not mutant:
        source += '''
theorem simultaneous : Frame.Layout witness ∧
    Loaded witness Frame.finishPC FinishFrame.header ∧
    Loaded witness Admission.entry Admission.image := by
  refine ⟨⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals
    simp only [Loaded, Coherent.image, Wipe.image, Wipe.boxBytes, Coherent.entry, Wipe.entry,
      Wipe.boxPC, Frame.entry, Frame.header, Frame.restore, Frame.ret, Frame.tailJump,
      Frame.finishPC, FinishFrame.header, Admission.entry, Admission.image,
      inlineEntry, inlineBytes, UInt32.reduceAdd]
    repeat' first | apply And.intro | exact True.intro | decide +kernel
#print axioms simultaneous
'''
    output = check_source(env, source, mutant)
    if not mutant:
        check_axioms(output, ['simultaneous'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('elf', nargs='?', default=DEFAULT, type=Path)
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
    finish_code = finish_body[:38]
    print(f'Finish PC={finish_pc:#x} file={finish_offset:#x} bytes={finish_code.hex()}')
    print(f'Box PC={box_pc:#x} file={box_offset:#x} bytes={box_code.hex()}')
    print(f'Wipe PC={wipe_pc:#x} file={start + wipe_pc - base:#x} bytes={wipe_code.hex()}')
    native = ROOT.parent / 'lean-native'
    for repo, module in [(native, 'LeanNative.Semantics.RV32Memory'), (ROOT, 'Spec.Fast.Journal')]:
        subprocess.run(['lake', 'build', module], cwd=repo, check=True,
                       env=dict(os.environ, LEAN_NUM_THREADS='2'))
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        (folder / 'verification').mkdir()
        paths = [folder, ROOT / '.lake/build/lib/lean', native / '.lake/build/lib/lean']
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
        for module in ['RV32Target', 'AcknowledgeValue', 'RV32Preserved', 'RV32Acknowledge',
                       'RV32Coherent', 'RV32Wipe', 'RV32Frame', 'RV32FinishFrame',
                       'RV32Admission']:
            build(env, folder, module)
        bind(env, pc, code, inline_pc, inline_code)
        bind_coherent(env, coherent_pc, coherent_code)
        bind_wipe(env, box_pc, box_code, wipe_pc, wipe_code)
        bind_frame(env, base, body, box_pc, box_code, finish_pc, finish_code)
        for index in [3, 0x84, 0xd4, 0xde]:
            altered = bytearray(body)
            altered[index] ^= 0x10
            bind_frame(env, base, altered, box_pc, box_code, finish_pc, finish_code, mutant=True)
            print(f'PASS rejected changed frame byte at +{index}')
        for index in range(len(finish_code)):
            altered = bytearray(finish_code)
            altered[index] ^= 0x10
            bind_frame(env, base, body, box_pc, box_code, finish_pc, altered, mutant=True)
            block = 'prologue' if index < 12 else 'scalar gate'
            print(f'PASS rejected changed finish {block} byte at +{index}')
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
