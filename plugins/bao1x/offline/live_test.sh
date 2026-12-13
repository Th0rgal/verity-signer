#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../build/provision"
inputs=()
for source in ../../hal/{live,charged,retained,journal}.c ../../offline/live_test.c; do
    output="$(basename "$source" .c).host.bc"
    clang-18 -std=c99 -O2 -Wall -Wextra -Werror -emit-llvm -c "$source" -o "$output"
    inputs+=("$output")
done
llvm-link-18 ../chain/arena.bc "${inputs[@]}" ../chain/{Lanes,Permute,Sponge,Chain,Work,Wots,Fors,Signer,Demo,Journal,Device}.ll Provision.ll -o live.host.bc
opt-18 -passes='internalize,globaldce' -internalize-public-api-list=main live.host.bc -o live.base.bc
clang-18 -O3 -mllvm -unroll-threshold=10000 live.base.bc -o live_test
./live_test < public.bin
