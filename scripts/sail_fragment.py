"""Print complete selected definitions from the pinned generated instruction file."""

import hashlib
from pathlib import Path
import sys


raw = (Path(sys.argv[1]) / 'LeanRV32D/InstsEnd.lean').read_bytes()
if hashlib.sha256(raw).hexdigest() != 'e5bf1378558f223db0e1059d14c1f37d7cb96dab012e771bda33978117639a25':
    raise SystemExit('unexpected generated instruction file')
print('''import LeanRV32D.BaseInsts
import LeanRV32D.Types
open Sail Sail.ArchSem
noncomputable section
namespace LeanRV32D
open ArchSem
namespace Functions
open ExecutionResult instruction rop iop regidx
''')
source = raw.decode()
for name in ['RTYPE', 'C_JR', 'C_MV', 'C_AND', 'C_OR', 'C_XOR', 'C_ADDI']:
    marker = f'\ndef execute_{name} '
    if source.count(marker) != 1:
        raise SystemExit('expected one ' + marker)
    start = source.index(marker)
    print(source[start:source.index('\n\n', start)])
print('end Functions\nend LeanRV32D')
