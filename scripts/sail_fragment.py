"""Extract Sail clauses, parameterizing jump platform hooks explicitly."""

import hashlib
from pathlib import Path
import sys


raw = (Path(sys.argv[1]) / 'LeanRV32D/InstsEnd.lean').read_bytes()
if hashlib.sha256(raw).hexdigest() != 'e5bf1378558f223db0e1059d14c1f37d7cb96dab012e771bda33978117639a25':
    raise SystemExit('unexpected generated instruction file')
print('''import LeanRV32D.BaseInsts
import LeanRV32D.Arithmetic
import LeanRV32D.MextInsts
import LeanRV32D.Types
open Sail Sail.ArchSem
noncomputable section
namespace LeanRV32D
open ArchSem
namespace Functions
open ExecutionResult instruction rop iop sop regidx Register
''')
source = raw.decode()
for name in ['RTYPE', 'BTYPE', 'JAL', 'JALR', 'C_JR', 'C_MV', 'C_AND', 'C_OR', 'C_XOR', 'C_ADDI',
             'ITYPE', 'SHIFTIOP', 'C_SLLI', 'C_SRLI', 'C_ANDI', 'C_LW', 'MUL']:
    marker = f'\ndef execute_{name} '
    if source.count(marker) != 1:
        raise SystemExit('expected one ' + marker)
    start = source.index(marker)
    clause = source[start:source.index('\n\n', start)]
    if name == 'BTYPE':
        clause = clause.replace('def execute_BTYPE ', '''def branchWithHook
    (jump_to : BitVec 32 → SailM ExecutionResult)
    (equal unequal : BitVec 32 → BitVec 32 → Bool)
    ''', 1)
        for operator, hook in [('==', 'equal'), ('!=', 'unequal')]:
            original = f'((← (rX_bits rs1)) {operator} (← (rX_bits rs2)))'
            if clause.count(original) != 1:
                raise SystemExit('unexpected BTYPE comparison')
            clause = clause.replace(original, f'({hook} (← (rX_bits rs1)) (← (rX_bits rs2)))')
    if name == 'JAL':
        clause = clause.replace('def execute_JAL ', '''def jalWithHook
    (jump_to : BitVec 32 → SailM ExecutionResult)
    ''', 1)
    if name == 'JALR':
        clause = clause.replace('def execute_JALR ', '''def jalrWithHooks
    (jump_to : BitVec 32 → SailM ExecutionResult)
    (update_elp_state : regidx → SailM Unit)
    ''', 1)
    print(clause)
print('end Functions\nend LeanRV32D')
