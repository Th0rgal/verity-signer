# RV32 Sail comparison, 2026-12-13

**Checked:** `verification/SailValues.lean` compares the two linked branch
function fields with `encdec_bop_backwards`, the branch predicate and PC
choice with generated unsigned comparisons, and SLTU with the generated
zero-extended result for every operand. `sltu_effect` rewrites the generated
RTYPE action for arbitrary register indices, preserving the order of the two
Sail reads and the destination write. `jr_expansion` checks C.JR expands to
JALR with zero immediate and x0 destination. Reversed operands differ at 4,7.
`return_target` checks bit-zero clearing. `return_effect` proves the mask
rewrite for any jump and ELP hooks, retaining failure propagation.

`shift_effect` rewrites the generated SLLI and SRLI register actions for all
32 RV32 shift counts. `compressed_shifts` checks C.SLLI and C.SRLI expansion,
retaining Sail's compact register mapping. `andi_effect` and `sltiu_effect`
use the generated sign extension for every 12-bit immediate. `candi_fields`
checks `decode16` for all 512 combinations of compressed register and mask
against Sail's register mapping and two-stage sign extension. `candi_expansion`
checks the generated expansion to ANDI. The halfword layout is supplied here,
not extracted from the Sail decoder.

`clw_fields` compares the byte decoder on all 2,048 combinations of compact
source, destination and immediate with Sail's register map and scaled offset.
The encoding comes from `model/extensions/C/zca_insts.sail:53`. `clw_expansion`
checks the generated expansion to a four-byte LOAD, not its memory action.
`clw_mutant` distinguishes offset bits 6 and 2. `mul_fields` checks function
fields 0 and 3. `mul_effect` compares the generated ordered reads and write
for MUL and MULHU with the validator's operators for arbitrary registers.
The signed low product and unsigned high product agree for all operand pairs.
The first low-product proof used `BitVec.ofInt_toInt`, which introduced
`Classical.choice`. A direct modular proof replaced it. All 32 printed roots
use at most `propext, Quot.sound` on Lean 4.36.0.

`squeeze_fields` checks the linked ORI and BLT words `0x007c6513` and
`0x00074563` and the corresponding BGE variant. `ori_effect` checks the
generated read, sign extension and register write for all immediates.
`signed_lt`, `signed_ge` and `signed_pc` compare signed decisions for all
operands with the validator's PC choice. `signed_effect` checks the BLT and
BGE actions including operand read order, signed displacement and jump hook.
The initial BTYPE extraction used `Classical.choice` even for BLT because
the definition also contains BEQ and BNE. Isolating each arm identified both
equality operators. The extractor parameterizes those two comparisons, not
the signed predicates. The result holds for arbitrary equality hooks and
does not check the BEQ or BNE actions.

`jal_fields` checks the linked JAL word `0xd58ff06f`, the sign extension of
its manually rearranged J fields, and the destination `0x60062e64` from
`0x6006390c`. `jal_effect` checks the generated action with this immediate
and x0 destination, including propagation of a failed jump. The encoding
layout is from `model/extensions/I/base_insts.sail:72`, not an extracted
decoder. The proof does not identify Sail's `get_next_pc` with PC + 4.

**Not checked:** equivalence of the entire Sail model, instruction dispatcher,
trap handling, effects interpreter, fetch, link address, ELP or device. The
branch comparison does not certify the Sail displacement decoder. `sltu_effect`
is an equality of Sail actions, not a proof about a concrete register file.
The generated `InstsEnd.lean` is about 48 MB. `sail_fragment.py` checks its
hash and extracts selected definitions under a smaller import set. For BTYPE,
JAL and JALR it changes the name and abstracts `jump_to`. JALR additionally
abstracts `update_elp_state`. The unparameterized JALR experiment depended on `Classical.choice`
and `sys_enable_experimental_extensions` and was rejected. This does not
prove either hook succeeds, preserves registers, or implements the ISA.
Extraction, name resolution, generation and compatibility edits are trusted.
The full file has not been built. Do not treat this as upstream certification.

## Replay

Use a disposable checkout, Sail 0.20.3 (`60695b1ea377048f0adc39c62671cd099b2ed9f6`,
Linux aarch64 archive SHA256 `bdb1d68ca6b3a9eb74c409e42e54f71e77418debe3376dabdaabf3b6cd2bcf2d`),
its `bin` on PATH and `SAIL_DIR` set to its `share/sail`. Put Lean 4.36.0
binaries directly on PATH, not the generated project's default 4.29.0.
Requires CMake, `patch`, Python 3 and the Codex `apply_patch` CLI.
Use sibling lean-native `01220da308c81afe0b9fd3bd966168ef15cb1413`.

```bash
set -euo pipefail
key=$PWD
work=$(mktemp -d)
cd "$work"
git init src
git -C src fetch --depth=1 https://github.com/riscv/sail-riscv f352d8b70e2ad3d0796c3771c57a42f60138057a
git -C src checkout --detach FETCH_HEAD
patch -d src -p1 < "$key/receipts/sail/registers.patch"
cmake -S src -B build -DCMAKE_BUILD_TYPE=RelWithDebInfo -DDOWNLOAD_CPP_DEPENDENCIES=OFF
cmake --build build --target generated_lean_rv32d -j2
cd build/model/Lean_RV32D
lake update
test "$(git -C .lake/packages/Sail rev-parse HEAD)" = c816ea7ad03cce98d51acee252540fd4215fede8
patch -d .lake/packages/Sail -p1 < "$key/receipts/sail/lean-sail.patch"
python3 "$key/scripts/sail_instruction_patch.py" | apply_patch
python3 "$key/scripts/sail_assert_patch.py" | apply_patch
bash "$key/scripts/check_sail_values.sh" "$PWD"
```

The full sequence passed from a fresh Sail checkout, including the six file
original hash checks, 84 build jobs and ten original proof roots. Rechecking
the existing generated model with the extended fragment passed all 17 roots
and an additional hash check for `Sail/Common.lean`. The subsequent C.LW
and multiplication replay passed 88 generated-library jobs and 24 roots,
also checking `Arithmetic.lean` and `MextInsts.lean`. LeanKey and lean-native
were existing local checkouts. The generated library warns about an
ambiguous `PreSail` namespace in `Sail/Sail.lean`.

## Changes to investigate upstream

* The unmodified backend rejected tuple-valued registers. The patch represents
  two optional tuples as named records, including their producers and consumers.
* lean-sail v6 requires an explicit `Nat.decLt` instance under 4.36.
* The generated 361-way instruction sum exceeds the runtime tag limit at
  constructor 244. The generator script nests the last 181 alternatives and
  adds match-pattern abbreviations. No alternatives are deleted.
* Four debug trigger payloads contain unresolved bit widths. The experiment
  binds an implicit bit count, retaining both AMO widths equal but not proving
  the Sail constraint relating bit count to byte count. These payloads are not
  used in the checked arithmetic. This is not a faithful debug-trigger model.
* Qualify generated `assert` calls to avoid Lean's `do` syntax and explicitly
  type the inner error in the RV32 architecture fallback as `SailM (BitVec 2)`.
