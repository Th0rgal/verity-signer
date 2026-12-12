"""Qualify generated calls to avoid the Lean 4.36 do-assert syntax."""

from pathlib import Path
import re


print('*** Begin Patch')
for source in sorted(Path('LeanRV32D').glob('*.lean')):
    changes = []
    for line in source.read_text().splitlines():
        updated = re.sub(r'^(\s*(?:\| none => |else )?)assert ', r'\1LeanRV32D.assert ', line)
        if source.name == 'PlatformConfig.lean' and line == '      throw Error.Exit))':
            updated = '      (throw Error.Exit : SailM (BitVec 2))))'
        if updated != line:
            changes.append((line, updated))
    if changes:
        print(f'*** Update File: {source}')
        for before, after in changes:
            print('@@', '-' + before, '+' + after, sep='\n')
print('*** End Patch')
