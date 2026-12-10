# lean-native main census of the port

- lean-native: `Th0rgal/lean-native` `891b9c1` (main), built with Lean 4.36.0 (`lake build lean-native`, `cc` from `gcc-wrapper-16.2.0`).
- leankey: Lean 4.36.0, `LEAN_PATH=.lake/build/lib/lean`.
- Command: `lean-native census LeanKey/<M>.lean --module LeanKey.<M>`; raw JSON in `receipts/host/census/`.

| Module | Lowered (proved) | Fallback | Fallback reasons |
| :--- | ---: | ---: | :--- |
| Keccak | 53 | 4 | closed constants |
| Params | 45 | 23 | 22 closed constants, 1 unsafe `ctorIdx` impl |
| Wots | 33 | 1 | `wotsSign`: large Nat literal (`ATTEMPTS = 2^32`) |
| Fors | 11 | 0 | |
| Scheme | 20 | 1 | `sign`: large Nat literal (`ATTEMPTS = 2^32`) |
| SelfTest | 2 | 2 | closed constants |
| Total | 164 | 31 | |

`emit-llvm LeanKey/Scheme.lean --arch arm64` produces LLVM that calls the lean-native runtime
(`scheme-runtime-calls.txt`): `alloc_ctor` (25), `reuse_or_alloc_ctor` (20), `alloc_closure` (14), and
boxed `Nat` arithmetic (`nat_pow`, `nat_div`, `nat_mod`). The List port therefore lowers, but not
heap-free. `TargetArch` has no 32-bit member (`x86_64`, `arm64`, `riscv64`, macOS variants).

Consequence for Q2: the on-chip code must be a fixed-buffer form of the port (`UInt32`/`UInt64`
scalars, `ByteArray` or static buffers, structural loops), tied to the List port by `@[csimp]`
equalities, plus a 32-bit target in lean-native.
