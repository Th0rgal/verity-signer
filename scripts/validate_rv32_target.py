"""Check the exact journal selector from the linked RAM fixture under RV32Leaf."""

import argparse
import hashlib
import os
from pathlib import Path
import struct
import subprocess


ROOT = Path(__file__).resolve().parents[1]
SYMBOL = 'l_LeanKey_Fast_Journal_target'
DEFAULT = ROOT / 'plugins/bao1x/build/adapter/layout.elf'


def _read_elf(path):
    raw = path.read_bytes()
    if len(raw) < 52 or raw[:7] != b'\x7fELF\x01\x01\x01' or struct.unpack_from('<HHI', raw, 16) != (2, 243, 1):
        raise ValueError('expected little-endian ELF32 RISC-V executable')
    table, = struct.unpack_from('<I', raw, 28)
    stride, count = struct.unpack_from('<HH', raw, 42)
    if stride != 32 or not 0 < count < 65535 or table + count * stride > len(raw):
        raise ValueError('invalid program headers')
    return raw, struct.iter_unpack('<8I', memoryview(raw)[table:table + count * stride])


def _mapped_bytes(raw, headers, addr, length, *, readonly):
    required_flags = 4 if readonly else 5
    offsets = []
    file_extents = []
    for kind, offset, virtual, physical, size, memory, flags, _ in headers:
        if kind != 1:
            continue
        if size > memory or offset + size > len(raw) or max(virtual, physical) + memory > 2**32:
            raise ValueError('invalid PT_LOAD extent')
        if not any(base < addr + length and addr < base + memory for base in (virtual, physical)):
            if readonly and size:
                file_extents.append((offset, offset + size))
            continue
        if flags != required_flags or physical != virtual or not virtual <= addr <= virtual + size - length:
            if readonly:
                raise ValueError('range must be wholly in identity-mapped read-only file bytes')
            raise ValueError('function must be wholly in identity-mapped RX file bytes')
        offsets.append(offset + addr - virtual)
    if len(offsets) != 1:
        mapping = 'read-only' if readonly else 'executable'
        raise ValueError(f'missing or ambiguous {mapping} mapping')
    start = offsets[0]
    if readonly:
        if start % 4:
            raise ValueError('unaligned read-only file offset')
        if any(lo < start + length and start < hi for lo, hi in file_extents):
            raise ValueError('ambiguous read-only file mapping')
    return hashlib.sha256(raw).hexdigest(), addr, start, raw[start:start + length]


def extract_readonly(path, addr, length):
    if (type(addr) is not int or type(length) is not int or addr < 0 or addr % 4
            or length <= 0 or length % 4 or addr + length > 2**32):
        raise ValueError('invalid read-only address or length')
    raw, headers = _read_elf(path)
    return _mapped_bytes(raw, headers, addr, length, readonly=True)


def extract(path, symbol=SYMBOL, length=6, *, binding='GLOBAL'):
    raw, headers = _read_elf(path)
    listing = subprocess.check_output(['llvm-readelf-18', '--wide', '--symbols', '-'], input=raw).decode()
    matches = [line.split() for line in listing.splitlines() if line.split()[-1:] == [symbol]]
    if len(matches) != 1 or matches[0][2:6] != [str(length), 'FUNC', binding, 'DEFAULT'] or not matches[0][6].isdigit():
        raise ValueError(f'expected one defined {length}-byte {binding.lower()} {symbol}')
    pc = int(matches[0][1], 16)
    if pc % 2 or length <= 0 or pc + length > 2**32:
        raise ValueError('invalid PC')
    return _mapped_bytes(raw, headers, pc, length, readonly=False)


def prove(pc, code):
    source = (ROOT / 'verification/RV32Target.lean').read_text()
    literal = ', '.join(f'0x{byte:02x}' for byte in code)
    source += f'''
open LeanNative.RV32Leaf LeanKey.Machine
def linkedCode : Code := ⟨{literal}⟩
theorem linkedDecode : Valid linkedCode .sltu 11 10 := by decide +kernel
theorem linkedTarget (fetch : Fetch) (regs : Reg → UInt32)
    (loaded : Loaded fetch {pc} linkedCode.bytes) :
    Returns fetch 2 ⟨{pc}, regs⟩ (LeanKey.Fast.Journal.target (regs 10) (regs 11)) := by
  exact target_refines linkedCode linkedDecode fetch ⟨{pc}, regs⟩
    (by change ({pc} : UInt32).toNat % 2 = 0; decide) loaded
#print axioms linkedTarget
#print axioms LeanKey.Machine.update_high
#print axioms LeanKey.Machine.interrupted_selection
'''
    paths = [ROOT / '.lake/build/lib/lean', ROOT.parent / 'lean-native/.lake/build/lib/lean']
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    result = subprocess.run(['lean', '--stdin'], input=source, text=True, capture_output=True, env=env)
    return result.returncode, result.stdout + result.stderr


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('elf', nargs='?', default=DEFAULT, type=Path)
    parser.add_argument('--mutants', action='store_true')
    args = parser.parse_args()
    for repo, module in [(ROOT.parent / 'lean-native', 'LeanNative.Semantics.RV32Leaf'),
                         (ROOT, 'Spec.Fast.Journal')]:
        subprocess.run(['lake', 'build', module], cwd=repo, check=True,
                       env=dict(os.environ, LEAN_NUM_THREADS='1'))
    digest, pc, offset, code = extract(args.elf)
    print(f'ELF SHA256 {digest} PC={pc:#x} file={offset:#x} bytes={code.hex()}')
    status, output = prove(pc, code)
    print(output, end='')
    roots = ('linkedTarget', 'LeanKey.Machine.update_high', 'LeanKey.Machine.interrupted_selection')
    if status or any(f"'{name}' depends on axioms: [propext, Quot.sound]" not in output.splitlines()
                     for name in roots):
        raise SystemExit('proof or axiom check failed')
    if args.mutants:
        for label, bad in [('operands', bytes.fromhex('3335b500') + code[4:]),
                           ('return', code[:4] + bytes.fromhex('8290'))]:
            status, diagnostic = prove(pc, bad)
            if not status or 'decide' not in diagnostic or 'false' not in diagnostic:
                raise SystemExit(f'unexpected {label} result: {diagnostic}')
            print(f'PASS rejected {label} mutation {bad.hex()}')


if __name__ == '__main__':
    main()
