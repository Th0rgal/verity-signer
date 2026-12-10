# Arena sponge (Keccak-256, SHAKE256): proof, lowering, random check

Code: `LeanKey/Fast/Sponge.lean`. The `Buf` arena is 4096 bytes: bytes 0 to 399 hold 50 lanes
(0 to 24 state, 25 to 49 scratch), and hash inputs and outputs live in `Region`s at or after byte
400. `sponge dom src dst s` zeroes the state, absorbs region `src` lane by lane (padding is built
into the last block by `inB`), then squeezes byte by byte into region `dst`. The loop tests use
`UInt32` only (`base ≤ len ∧ 136 ≤ len - base` for a whole block; `whole_iff` proves it equal to
the `Nat` test).

## Proof

All axioms within {propext, Quot.sound} (`python3 scripts/axiom_audit.py`: 285 theorems).

- `Spec/Fast/Frame.lean`: lane writes and `permute` keep every byte from 400 on (`permute_hi`);
  writes from 400 on keep the lanes (`view_lo`); the bytes of a region as a list (`msgL`).
- `Spec/Fast/Blocks.lean`: bytes of `padBlock`, of `take`/`drop` blocks, of 8-byte word lists.
- `Spec/Fast/Absorb.lean`: `xorLanes_spec`, `absorb_step` (XOR then permute refines
  `absorbBlock`), `absorbF_spec` (refines `absorb` on the rest of the message).
- `Spec/Fast/Sponge.lean`: `squeezeF_spec` (output byte `q` is `outByte a q`), `take_squeeze`
  (the spec squeeze has the same bytes), and the two main theorems:
  - `sponge_shake256 : msgL (sponge shakePadFirst src dst s) dst = shake256 (msgL s src) dst.len.toNat`
  - `sponge_keccak256 : dst.len.toNat = 32 → msgL (sponge padFirst src dst s) dst = digestBytes (keccak256 (msgL s src))`

Not yet done: wiring into `Params.keccak256`/`shake256` for WOTS, trees and FORS (those callers
still use the `List` spec; the fixed-buffer versions come next).

## Random check (native)

`RandomCheck.lean`, run with `lake env lean --run`: `mismatches: 0 / 84` (message lengths 0 to
1500 across block boundaries, output lengths 18 to 504, SHAKE256 and Keccak-256).

## Lowering (lean-native main `2b355c0`, clang 21.1.8, rv32imac, -Oz)

Outside the `___boxed` wrappers (not called on the device path), the only calls are
`lean_native_rt_box` (scalar tag), `byte_array_uget`/`uset`, `uint32_to_usize`, `unbox`,
and `zeroF`/`absorbF`/`xorLanes`/`squeezeF`/`permute`.
No `Nat` arithmetic, no allocator call, no object field read: a `Region` packs offset and length
in one `UInt64` (`off + len * 2^32`, `pack_off`/`pack_len`), so it is passed in registers and
building one allocates nothing. No self-calls remain. Worst-case stack, from `Sp32.su`:
sponge 32 + max(absorbF 32 + max(xorLanes 160, permute 336), squeezeF 64 + permute 336) =
432 bytes, plus the frames of runtime leaf calls.

lean-native origin/main has since moved to `3f69b5a` (#51 inlines runtime shims into the native
cone; #53 to #56 docs and CI). ROADMAP: LN-A5 and LN-B1 delivered, no open targets. The lowering
above was not rerun on `3f69b5a`.
