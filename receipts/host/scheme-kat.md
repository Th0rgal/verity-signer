# Host receipt: the scheme against the pinned standard fixture

## Scope

`LeanKey/{Params,Wots,Fors,Scheme}.lean` port `formal/Scheme/Spec.lean` of `ethereum/lean-sphincs` at
`86b9b9b59cb34ffb167fa28fb883d322c7a8bb67`, with the `Perm` oracle fixed to Keccak-f[1600]. This
receipt records that the port, run natively on the host, reproduces the public key and the
5,646-byte signature of the standard fixture byte for byte, and that the pinned Python
implementation `evm/sphincs.py` (independent of this port) accepts the port's output and agrees on
every rejection case.

Not covered: the device (Q3), the automated profile on silicon, any security theorem. The upstream
SUF-CMA proof is about the upstream scheme in its model; this port agrees with it definition by
definition and on these vectors, it does not re-prove it.

## Fixture

| Item | Value |
|---|---|
| Profile | standard, `b = 10`, lifetime limit 340,000 |
| Seed | `80 81 ... 9f` (32 bytes) |
| Message | `a0 a1 ... c3` (36 bytes) |
| Public key | `44912ee3d24337b15f6a4a72f5a7660a52498f47d487be44cb276ae40de787f98b48a2d3` |
| Signature SHA-256 | `c4695ca32e892dea01f77d1535bed0482204c3f65590545935a49e7d98fbca85` (5,646 bytes) |

## Commands

```sh
export PATH=/nix/store/66125c49ilgl107zdyh46vq929j9pk96-lean4-bin-4.35.0/bin:$PATH
lake build scheme-kat
# NixOS only: give the binary the system loader
cp .lake/build/bin/scheme-kat /tmp/opencode/scheme-kat
G=/nix/store/1q857rs68rs3gijls9wdnsjqnwnv5zd8-glibc-2.44-57
patchelf --set-interpreter $G/lib/ld-linux-aarch64.so.1 --set-rpath $G/lib /tmp/opencode/scheme-kat
python3 scripts/scheme_kat.py --dir /tmp/opencode/kat-out --bin /tmp/opencode/scheme-kat \
  --json receipts/host/scheme-kat.json --log receipts/host/scheme-kat.log
```

`scripts/scheme_kat.py` first checks the vendored upstream files in `refs/lean-sphincs/` against
`SHA256SUMS`, runs the native binary (31 checks of `Tests/Scheme.lean`, which also writes the key and
signature as hex), then runs 16 cross-checks with `evm/sphincs.py`.

## Results

| Check | Result |
|---|---|
| Native `scheme-kat` | 31 of 31 checks, exit 0 |
| Python cross-check | 16 of 16 checks, exit 0 |
| Produced public key | equal to the pinned value and to Python's `keygen` |
| Produced signature | equal to the pinned signature and to Python's `sign`; Python `verify` accepts |
| Rejections | reversed message, last-bit flip, one byte short and long, long key, pinned sum-341 counter: rejected by both |
| Host keygen (native, m2air aarch64) | 35,739 ms |
| Host sign (native) | 5,217 ms |
| Python keygen / sign | 140.8 s / 19.0 s |
| Negative control | a port with one mutated byte in signing (`/tmp/opencode/mutant-port`) fails `produced-signature` and `produced-verifies`, exit 1 |

Raw output: [`scheme-kat.log`](scheme-kat.log). Machine-readable: [`scheme-kat.json`](scheme-kat.json).

## Change since the first run

`verify` now ends with `decide (M = root)` instead of `M == root`: the `BEq` of `List UInt8` in
Lean 4.35 depends on `Classical.choice`, which the axiom gate forbids. Both compute the same
boolean. The receipt above was regenerated after the change.
