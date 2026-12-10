# Host receipt: Keccak-f[1600] in fixed-buffer form through lean-native main

This replaces the conclusion of `../lowering-probe.md`, which was taken with lean-native v0.5.0.

| Item | Value |
|---|---|
| lean-native | `Th0rgal/lean-native` main `891b9c1` built locally (`emit-llvm`); `origin/main` is `653b3ff` (audit-only change, no lowering change) |
| Lean | 4.36.0 |
| Source | `K.lean` (probe, not part of the port; `sorry` on bounds and termination) |
| Cross-compile | clang 21.1.8 `--target=riscv32-unknown-none-elf -march=rv32imac -mabi=ilp32 -Oz -ffreestanding -fstack-usage`, after rewriting the triple and data layout of the emitted module |
| Hashes | `SHA256SUMS` (`K.ll`, `K32.o`) |

## What lowers

The probe keeps the 25 lanes plus a 25-lane scratch in one 400-byte `ByteArray` and uses `UInt32`
loop counters and well-founded recursion over them. There is no `Nat`, `List` or `Vector`.
lean-native main lowers every function of it:

- the loops `thetaRhoPi`, `chi` and `rounds` become direct self-calls in tail position, and clang
  turns them into loops (no recursive call is left in the object);
- the round constants and rotations become `switch` tables over `UInt32`.

## What it still calls (relocations in `K32.o`)

| Call | Count | Allocates |
|---|---|---|
| `lean_native_rt_byte_array_uget`, `_uset` | 216, 40 | `uset` copies when the array is shared; never shared on this path |
| `lean_native_rt_box(0)` | 256 | no: a tagged scalar for the erased proof argument |
| `lean_native_rt_uint32_to_usize`, `unbox_uint32`, `box_uint32` | 30, 10, 1 | `box_uint32` allocates on 32-bit targets |
| `lean_native_rt_alloc_ctor`, `reuse_or_alloc_ctor`, `ctor_*_uint64`, `dec` | 3, 2, 8, 13 | yes, but only inside the `___boxed` wrappers, which nothing on the path calls |

Stack usage (`K32.su`) is static for every function. The largest frame is `thetaRhoPi` at 144
bytes, and the deepest chain (`keccakF`, `rounds`, `thetaRhoPi`) is under 300 bytes.

## Consequence for Q2

The route to the chip does not need a new lowering for loops. It needs three things:

1. **A fixed-buffer form of the port**, proved equal to the `List` port, with `@[csimp]` or
   explicit equality theorems. This is work in leankey.
2. **A 32-bit target in lean-native.** `TargetArch` has no 32-bit member. `emit-llvm` emits
   64-bit `usize` (`i64` indices), and the triple is rewritten afterwards. That rewrite is
   unsound wherever `usize` meets a pointer, which happens inside the runtime. The fix belongs to
   `LeanNative/IR/**` and `Backend/**`, which are active-overlap globs in lean-native's
   `ROADMAP.md`.
3. **A freestanding runtime** for the `byte_array` and `box` calls on a static arena. Proving the
   result heap-free needs a link-time symbol check, because the `___boxed` wrappers must be
   removed by `--gc-sections` and the check must find no `alloc` symbol left.

The board image of Q2 cannot be built until item 2 exists. Item 1 does not depend on it.
