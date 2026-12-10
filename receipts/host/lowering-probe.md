# Host receipt: what `lean-native` v0.5.0 lowers for the RV32 target

Tool: `/run/current-system/sw/bin/lean-native compile-llvm --arch wasm32` (turbo-lean 0.1.0-f240450),
the lowering used by `scripts/build_rv32.sh`. Probe sources were in `/tmp/opencode/rv/p/`, run on
2026-12-10.

| Probe | Construct | Result |
|---|---|---|
| `LeanKey/SelfTest.lean` | the port (`List UInt8`, `Nat`, `decide`) | refused: `Unsupported payload-carrying constructor List.cons in Stage 1B` |
| A | `UInt64` shifts and xor | lowered, no heap call in the function |
| B | structure of two `UInt64` | lowered, no heap call in the function |
| C, G | structural recursion on `Nat` | refused: runtime `Nat` parameter |
| H, I | well-founded recursion on `UInt32` | refused: `self-tail recursion ... no qualified loop lowering` |
| J | `for _ in [0:24]` | refused: same loop error |
| D | `Array UInt64` | refused: `unsupported erased runtime argument` |
| E | `ByteArray` | refused: same |
| F | pair carrying a tagged pointer | refused: non-scalar argument |
| K | higher-order function | refused: closure parameter |

Conclusion: this lowering accepts only loop-free scalar code over fixed-width integers and
structures of them. The legacy `LeanKey/BootSelfTest.lean` fits that subset because it is three
straight-line `UInt32` functions. The port of the scheme does not fit, and neither would any
faithful rewrite of it, because the scheme needs loops (hash chains, trees, the counter search).

Consequence for the plan: Q2's "emit the signer for RV32 through the existing lowering" is blocked
by the tool, not by the port. No device signing (Q3) can run Lean code for the scheme until the
route to the target changes.
