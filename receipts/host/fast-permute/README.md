# Fixed-buffer Keccak-f[1600]: proof, lowering, random check

Code: `LeanKey/Fast/{Lanes,Idx,Permute}.lean`. The state lives in a 400-byte `ByteArray`
(lanes 0 to 24 state, 25 to 49 scratch), with `UInt32` loop counters and `uget`/`uset`.

## Proof

`Spec.Fast.permute_view : view (permute s) = keccakF1600 (view s)` (`Spec/Fast/Permute.lean`),
built on `ld_st` (lane read after write, `LeanKey/Fast/Lanes.lean`), `trp_spec` and `chiF_spec`
(`Spec/Fast/Loops.lean`), and `linear_pi` (`Spec/Fast/Linear.lean`). Constant tables (rho, pi,
round constants) are checked against the spec by `decide`. `python3 scripts/axiom_audit.py`:
230 theorems, axioms within {propext, Quot.sound}. `Array.getElem_ofFn` from core pulls in
`Classical.choice`, so `Spec.Fast.getElem_ofFn'` reproves it by induction on `Array.ofFn.go`.

Not yet done: the `@[csimp]` wiring into `shake256` (needs the sponge on `Buf` first).

## Random check (native)

`RandomCheck.lean`, run with `lake env lean --run`: `mismatches: 0 / 200` random states.

## Lowering (lean-native main `653b3fffd9c4e6d5a96144920b5e0a738c0b5d25`, clang 21.1.8, rv32imac, -Oz)

Calls from `permute`, `roundsF`, `trp`, `chiF` in the object file: only
`lean_native_rt_box` (`lean_box`, a scalar tag for erased proof arguments, no allocation),
`lean_native_rt_byte_array_uget`/`uset`, `lean_native_rt_uint32_to_usize`, and
`roundsF -> trp, chiF`. No self-calls remain (loops compiled to iteration), so the worst-case stack
is permute 0 + roundsF 80 + max(trp 256, chiF 80) = 336 bytes (`P32.su`), plus the frames of the runtime leaf calls listed above.

`uset` stays allocation-free only if the buffer is unshared; the admission check that enforces
this is still the planned lean-native PR.
