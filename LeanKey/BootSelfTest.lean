/-
  LeanKey.BootSelfTest — Pure freestanding Lean 4 RV32IMAC entry kernel.

  Compiled via `lean-native` -> LLVM IR -> RV32IMAC machine code with zero
  heap allocations, zero runtime dependencies, and zero Rust.
-/

namespace LeanKey.BootSelfTest

/-- NIST FIPS 202 `Keccak-f[1600](0^1600)` exact 64-bit lane `(0, 0)` = `0xF1258F7940E1DDE7`
    (low 32-bit LE word `0x40E1DDE7`, high 32-bit LE word `0xF1258F79`). -/
@[export leankey_verify_keccak_zero_lane0]
def verifyKeccakZeroLane0 (obsLo obsHi : UInt32) : UInt32 :=
  if obsLo == 0x40E1DDE7 && obsHi == 0xF1258F79 then 1 else 0

/-- Sum the 16 base-4 (2-bit) Winternitz digits packed in a 32-bit word (`w = 4`). -/
@[export leankey_base4_sum_u32]
def base4SumU32 (word : UInt32) : UInt32 :=
  let m : UInt32 := 3
  ((word >>> 0)  &&& m) + ((word >>> 2)  &&& m) + ((word >>> 4)  &&& m) + ((word >>> 6)  &&& m) +
  ((word >>> 8)  &&& m) + ((word >>> 10) &&& m) + ((word >>> 12) &&& m) + ((word >>> 14) &&& m) +
  ((word >>> 16) &&& m) + ((word >>> 18) &&& m) + ((word >>> 20) &&& m) + ((word >>> 22) &&& m) +
  ((word >>> 24) &&& m) + ((word >>> 26) &&& m) + ((word >>> 28) &&& m) + ((word >>> 30) &&& m)

/-- Freestanding Lean 4 WOTS+C target-sum checker (`l = 64` base-4 digits = 128 bits = four `UInt32` words).
    Returns `1` iff the 64 base-4 digits sum to `targetSwn` (`128` for `leanSphincs-s`). -/
@[export leankey_wots_sum64_check]
def wotsSum64Check (w0 w1 w2 w3 targetSwn : UInt32) : UInt32 :=
  let total := base4SumU32 w0 + base4SumU32 w1 + base4SumU32 w2 + base4SumU32 w3
  if total == targetSwn then 1 else 0

end LeanKey.BootSelfTest
