#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
(cd refs/lean-sphincs && sha256sum --check SHA256SUMS)
plugin=$PWD/plugins/bao1x
cd "$plugin/build/chain"
for name in arena host; do
    clang-18 -O3 -emit-llvm -c "$plugin/offline/$name.c" -o "$name.bc"
done
llvm-link-18 arena.bc host.bc {Lanes,Permute,Sponge,Chain,Work,Wots,Fors,Signer,Demo,Journal,Device}.ll -o all.bc
opt-18 -passes='internalize,globaldce' -internalize-public-api-list=main all.bc -o base.bc
clang-18 -O3 -mllvm -unroll-threshold=10000 base.bc -o host
python3 -B -u "$plugin/offline/host.py"
