# Host receipt: `LeanKey.Keccak` known answers

## Scope

`LeanKey/Keccak.lean` is the pure port of `formal/Scheme/Keccak.lean` and `formal/Scheme/Shake.lean`.
This receipt records that it reproduces every known answer of `formal/Tests/Vectors.lean`, by two
independent routes: the Lean `#guard`s of `Tests/Keccak.lean`, evaluated by the build, and a Python
re-derivation of the same vectors with OpenSSL and `hashlib`.

Scheme-level equivalence (key generation, signing, verification) is not covered here.

## Pin and toolchain

| Item | Value |
|---|---|
| Upstream | `ethereum/lean-sphincs` at `86b9b9b59cb34ffb167fa28fb883d322c7a8bb67` |
| Upstream at port time | `37ee4a1e0ac6d0f803c811fc1fd82c3f60a09a35`; `formal/Scheme/{Keccak,Shake}.lean` and `formal/Tests/Vectors.lean` are identical at both commits |
| Lean | 4.35.0, `aarch64-unknown-linux-gnu`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Keccak-256 oracle | OpenSSL 3.5.9, `openssl dgst -keccak-256` |
| SHAKE256 oracle | CPython `hashlib.shake_256` |

## Commands

```sh
LEAN=/nix/store/66125c49ilgl107zdyh46vq929j9pk96-lean4-bin-4.35.0/bin
$LEAN/lake build LeanKey.Keccak Tests.Keccak
python3 scripts/keccak_kat.py --json receipts/host/keccak-kat.json
```

Raw output: [`keccak-kat.log`](keccak-kat.log). Per-vector results: [`keccak-kat.json`](keccak-kat.json).

## Results

| Check | Result |
|---|---|
| `lake build LeanKey.Keccak Tests.Keccak` | exit 0 |
| `Tests/Keccak.lean` `#guard`s | 24 guards, all evaluate to `true` |
| `python3 scripts/keccak_kat.py` | 43 of 43 checks passed, exit 0 |
| Negative control | a copy of `Tests/Keccak.lean` with one expected digest byte changed fails with `did not evaluate to \`true\`` |

Vectors covered: Keccak-256 of the empty message, `"abc"` and the ramps of 0, 84, 135, 136, 137, 272
and 300 bytes, in both the four-little-endian-word form (`#v[...]`) and the byte form; SHAKE256 of the
empty message, `"abc"` and the ramps of 72, 80, 82, 84, 135, 136, 137, 272 and 300 bytes read to 126
bytes; reads past the first block (136, 137, 272, 273, 300 and 408 bytes); and windows of the 82-byte
ramp read to 648 and 18,432 bytes.

The negative control is what shows the guards execute rather than being skipped: the mutated copy
fails at the first changed expectation, and the unmutated file builds.

## Port fidelity

Each definition keeps the upstream name and body. Two deliberate differences:

- The permutation argument of the `...With` sponges is fixed to `keccakF1600`, so there is no oracle
  monad and no Mathlib dependency.
- `shake256` returns `List UInt8` and truncates with `List.take`, where upstream indexes the same
  concatenated blocks with `Vector.ofFn`. `rateBytes` builds the same 136 bytes with
  `(List.range 17).flatMap wordBytes` instead of `Vector.ofFn`.

## What is not shown

- No key generation, signing or verification yet, so no fixture public key or signature.
- No claim about the `Profile.limit` values, which upstream changed at `86b9b9b`.
- No target build: this is host-only.
