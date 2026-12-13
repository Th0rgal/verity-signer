#!/usr/bin/env bash
set -euo pipefail
model=$(realpath "${1:?pass the generated Lean_RV32D directory}")
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
(
    cd "$model"
    test "$(git -C .lake/packages/Sail rev-parse HEAD)" = c816ea7ad03cce98d51acee252540fd4215fede8
    sha256sum -c <<'END'
eb9ec1b112a99133f6f628a22c896a135a1e7738fa3eae6852f65bd7722f4fa3  LeanRV32D/Defs.lean
7358e36ca6b5c6226cb3e195a58316435b64d8501935d671466f370014bcdf4d  LeanRV32D/Arithmetic.lean
05ee2d8d57509cf7c953bad2596d41bb4bdcd2f3d41cfd7bb91b6ec51848209d  LeanRV32D/MextInsts.lean
b12ff3a61acb1f2d604beae90269bd92d32f56fd32f4dfd8611083644a825fd2  LeanRV32D/Arith.lean
d33d028036888c4622f0acca22b29f71008e41ec6a42ec2e06eaab062402d47f  LeanRV32D/Prelude.lean
d3a0ab4036f549faf3784f8f322efb974709bb9ce53dd5bb3e250dc3de63517f  LeanRV32D/BaseInsts.lean
fe5e2ccf946adc68c540a8233bec92e789ed528ea3bac58c47524654d8446ab7  LeanRV32D/PlatformConfig.lean
bd4877931ee554d3e999b9311761df0a2e74f48612130b21b65f6e694cbffb79  .lake/packages/Sail/Sail/ArchSemSequential.lean
5269603c159519b598edf26b39cc8ff5b0d54a79846b2b652f303950719d8452  .lake/packages/Sail/Sail/Common.lean
END
    lake build LeanRV32D.BaseInsts LeanRV32D.Types LeanRV32D.Arithmetic LeanRV32D.MextInsts
)
(cd ../lean-native && lake build LeanNative.Semantics.RV32Memory)
export LEAN_PATH="$model/.lake/build/lib/lean:$model/.lake/packages/Sail/.lake/build/lib/lean:$PWD/../lean-native/.lake/build/lib/lean"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
report="$build/report"
python3 scripts/sail_fragment.py "$model" > "$build/SailFragment.lean"
(cd "$build" && lean -DwarningAsError=true -o SailFragment.olean SailFragment.lean)
export LEAN_PATH="$build:$LEAN_PATH"
lean -DwarningAsError=true verification/SailValues.lean | tee "$report"
for root in unsigned_lt unsigned_ge sltu branch_pc branch_fields reversed_mutant sltu_effect jr_expansion \
            jal_fields jal_effect squeeze_fields ori_effect signed_lt signed_ge signed_pc signed_effect \
            andi_effect candi_fields candi_expansion sltiu_effect compressed_shifts shift_values shift_effect \
            clw_expansion clw_fields clw_mutant mul_fields mul_low mul_high mul_effect return_target return_effect; do
    grep -Fxq -e "'LeanKey.SailValues.$root' depends on axioms: [propext]" \
        -e "'LeanKey.SailValues.$root' does not depend on any axioms" \
        -e "'LeanKey.SailValues.$root' depends on axioms: [propext, Quot.sound]" "$report"
done
