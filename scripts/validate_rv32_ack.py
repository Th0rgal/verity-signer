"""Bind the acknowledgement and coherent snapshots to the linked RAM fixture."""

import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from validate_rv32_target import DEFAULT, ROOT, extract


def build(env, folder, module):
    source = Path('verification', module + '.lean')
    output = folder / source.with_suffix('.olean')
    report = subprocess.run(['lean', '-DwarningAsError=true', '-o', output, source],
                            cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE)
    print(report.stdout, end='')
    report.check_returncode()
    roots = [line.split()[-1] for line in (ROOT / source).read_text().splitlines()
             if line.startswith('#print axioms ')]
    if not roots or any(f"'{name}' depends on axioms: [propext, Quot.sound]" not in report.stdout.splitlines()
                        for name in roots):
        raise SystemExit('unexpected axiom report')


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
    if not mutant and "'linkedAck' depends on axioms: [propext, Quot.sound]" not in output.splitlines():
        raise SystemExit('unexpected linked proof axioms')


def bind_coherent(env, pc, code, mutant=False):
    source = f'''import verification.RV32Coherent
open LeanKey.Machine.Coherent
theorem linkedCoherent : entry = {pc} ∧ image = {list(code)} := by decide +kernel
'''
    check_source(env, source, mutant)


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
    native = ROOT.parent / 'lean-native'
    for repo, module in [(native, 'LeanNative.Semantics.RV32Leaf'), (ROOT, 'Spec.Fast.Journal')]:
        subprocess.run(['lake', 'build', module], cwd=repo, check=True,
                       env=dict(os.environ, LEAN_NUM_THREADS='2'))
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        (folder / 'verification').mkdir()
        paths = [folder, ROOT / '.lake/build/lib/lean', native / '.lake/build/lib/lean']
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
        for module in ['RV32Target', 'AcknowledgeValue', 'RV32Acknowledge', 'RV32Coherent']:
            build(env, folder, module)
        bind(env, pc, code, inline_pc, inline_code)
        bind_coherent(env, coherent_pc, coherent_code)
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
