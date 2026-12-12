"""Emit an apply_patch for the pinned Sail output, preserving all instruction payloads."""

import hashlib
from pathlib import Path
import re


source = Path('LeanRV32D/Defs.lean')
raw = source.read_bytes()
if hashlib.sha256(raw).hexdigest() != '9151937fa5fb4e69ce6fbc8032e85f5f04e68920f6b393daab737a9ebb9567e1':
    raise SystemExit('unexpected generated Defs')
start = raw.decode().index('inductive instruction where\n')
end = raw.decode().index('  open instruction\n', start)
original = raw.decode()[start:end].splitlines()
fields = original[1:-1]
if len(fields) != 361 or original[-1] != '  deriving Inhabited, Repr':
    raise SystemExit('unexpected instruction shape')
constructors = []
for field in fields[180:]:
    match = re.fullmatch(r'  \| (\w+) \(_ : (.+)\)', field)
    if not match:
        raise SystemExit('unexpected variant: ' + field)
    name, payload = match.groups()
    constructors.append(f'@[match_pattern] abbrev instruction.{name} (arg : {payload}) : instruction := '
                        f'.extended (ExtendedInstruction.{name} arg)')
replacement = ['inductive ExtendedInstruction where', *fields[180:], original[-1], '',
               original[0], *fields[:180], '  | extended (_ : ExtendedInstruction)', original[-1], '',
               *constructors]
print('*** Begin Patch', f'*** Update File: {source}', '@@', sep='\n')
for line in original:
    print('-' + line)
for line in replacement:
    print('+' + line)
for line in raw.decode().splitlines():
    if '(BitVec (8 * _))' in line:
        print('@@', '-' + line, '+' + line.replace('(_ :', '{bits : Nat} (_ :').replace(
            '(BitVec (8 * _))', 'BitVec bits'), sep='\n')
print('*** End Patch')
