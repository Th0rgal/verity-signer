#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
root=$PWD
(cd refs/lean-sphincs && sha256sum --check SHA256SUMS)
out=$root/plugins/bao1x/build/provision
mkdir -p "$out"
lake env ../lean-native/.lake/build/bin/lean-native emit-llvm LeanKey/Fast/Provision.lean -o "$out/Provision.ll"
cd "$out"
sed -i 's/@lp_leankey_LeanKey_Fast_/@l_LeanKey_Fast_/g' Provision.ll
clang-18 -O3 -Wall -Wextra -Werror -emit-llvm -c ../../offline/provision.c -o fixture.bc
llvm-link-18 ../chain/arena.bc fixture.bc ../chain/{Lanes,Permute,Sponge,Chain,Work,Wots,Fors,Signer,Demo,Journal,Device}.ll Provision.ll -o all.bc
opt-18 -passes='internalize,globaldce' -internalize-public-api-list=main all.bc -o base.bc
clang-18 -O3 -mllvm -unroll-threshold=10000 base.bc -o fixture
./fixture > public.bin
PYTHONPATH="$root/scripts:$root/refs/lean-sphincs/evm" python3 -B - <<'PY'
from pathlib import Path
from hashlib import sha256
import gen_scheme_kat, sphincs
from scheme_kat import REFS

raw = Path('public.bin').read_bytes()
tree, digest, signature = raw[:37090], raw[37090:37122], raw[37122:]
blocks = gen_scheme_kat.collect((REFS / 'formal/Tests/Spec.lean').read_text())
public, expected = [bytes.fromhex(''.join(blocks[name]['hex'])) for name in ('publicKey', 'signature')]
if digest != sphincs.keccak256(tree) or tree[32:50] + tree[82:100] != public:
    raise SystemExit('retained key digest or public key mismatch')
if signature != expected or not sphincs.verify(public, bytes(range(160, 196)), signature):
    raise SystemExit('restored signature mismatch')
print('retained Keccak-256', digest.hex())
print('PASS restored last ticket, refusal, wipe, Python oracle, signature SHA256', sha256(signature).hexdigest())
PY
