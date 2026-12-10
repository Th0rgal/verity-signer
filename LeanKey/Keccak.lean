/-
  LeanKey.Keccak: Keccak-f[1600], Keccak-256 and SHAKE256 as pure functions.

  Port of `formal/Scheme/Keccak.lean` and `formal/Scheme/Shake.lean` of ethereum/lean-sphincs at
  86b9b9b59cb34ffb167fa28fb883d322c7a8bb67 (both files are byte-identical at 37ee4a1, where the
  port was first written). Thirteen definitions keep the upstream name and body. The changes: the
  permutation argument `π` of the `...With` sponges is fixed to `keccakF1600` (no oracle monad, no
  Mathlib), `rateBytes` is rewritten over lists, and `shake256` returns `List UInt8` and truncates
  with `List.take` (upstream indexes the same concatenated blocks with `Vector.ofFn`). Agreement
  with upstream on these rests on the KATs.
-/

namespace LeanKey.Keccak

abbrev KeccakState := Vector UInt64 25

def keccakRC : List UInt64 := [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
  0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- The rotation of each lane, by index `x + 5y`. -/
def keccakRho : List Nat :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

/-- The lane permutation: where lane `i = x + 5y` lands. -/
def keccakPi (i : Nat) : Nat := i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)

/-! ### Keccak-f[1600] -/

def lane (a : KeccakState) (i : Nat) : UInt64 := a.toArray.getD i 0

/-- Rotate a lane left by `n < 64` bits. -/
def rot (x : UInt64) (n : Nat) : UInt64 :=
  if n = 0 then x else (x <<< n.toUInt64) ||| (x >>> (64 - n).toUInt64)

/-- A round's linear part: theta, then rho and pi (`b[keccakPi i] = rot a[i] keccakRho[i]`). -/
def linear (a : KeccakState) : KeccakState :=
  let c : Vector UInt64 5 := Vector.ofFn fun x =>
    lane a x.val ^^^ lane a (x.val + 5) ^^^ lane a (x.val + 10) ^^^ lane a (x.val + 15) ^^^
      lane a (x.val + 20)
  let cAt := fun x => c.toArray.getD x 0
  let a : KeccakState := Vector.ofFn fun i =>
    lane a i.val ^^^ cAt ((i.val + 4) % 5) ^^^ rot (cAt ((i.val + 1) % 5)) 1
  (List.range 25).foldl
    (fun b i => b.setIfInBounds (keccakPi i) (rot (lane a i) (keccakRho.getD i 0)))
    (Vector.replicate 25 0)

/-- One round of Keccak-f[1600] with the round constant `rc`: the linear part, then chi and iota. -/
def round (a : KeccakState) (rc : UInt64) : KeccakState :=
  let b := linear a
  let a : KeccakState := Vector.ofFn fun i =>
    lane b i.val ^^^ (~~~ lane b (i.val - i.val % 5 + (i.val + 1) % 5) &&&
      lane b (i.val - i.val % 5 + (i.val + 2) % 5))
  a.setIfInBounds 0 (lane a 0 ^^^ rc)

def keccakF1600 (a : KeccakState) : KeccakState := keccakRC.foldl round a

/-- A Keccak-256 digest: its 32 bytes as four little-endian 64-bit words. -/
abbrev Digest256 := Vector UInt64 4

/-! ### Keccak-256 -/

/-- The rate: a block is 136 bytes, 17 lanes. -/
def rate : Nat := 136

def padFirst : UInt8 := 0x01

def padLast : UInt8 := 0x80

def littleEndianLane (bytes : List UInt8) (i : Nat) : UInt64 :=
  (List.range 8).foldl (fun acc k => acc ||| ((bytes.getD (8 * i + k) 0).toUInt64 <<<
      (8 * k).toUInt64)) 0

def absorbBlock (state : KeccakState) (block : List UInt8) : KeccakState :=
  keccakF1600 (Vector.ofFn fun i =>
    if i.val < 17 then lane state i.val ^^^ littleEndianLane block i.val else lane state i.val)

/-- The last block: the remaining 0 to 135 bytes, the padding's first byte `first`, zeros, and
`padLast` XORed into the last byte. -/
def padBlock (first : UInt8) (remainingBytes : List UInt8) : List UInt8 :=
  ((remainingBytes ++ List.replicate (rate - remainingBytes.length) 0).modify
      remainingBytes.length (· ^^^ first)).modify (rate - 1) (· ^^^ padLast)

/-- Absorb `data` into `state`: `wholeBlockCount` whole blocks of 136 bytes, then the padded last
block. -/
def absorb (first : UInt8) : (wholeBlockCount : Nat) → KeccakState → List UInt8 → KeccakState
  | 0, state, data => absorbBlock state (padBlock first data)
  | wholeBlockCount + 1, state, data =>
    absorb first wholeBlockCount (absorbBlock state (data.take rate)) (data.drop rate)

def keccak256 (data : List UInt8) : Digest256 :=
  let state := absorb padFirst (data.length / rate) (Vector.replicate 25 0) data
  #v[lane state 0, lane state 1, lane state 2, lane state 3]

/-! ### Bytes of words and digests -/

def wordBytes (w : UInt64) : List UInt8 :=
  (List.range 8).map fun k => (w >>> (8 * k).toUInt64).toUInt8

def digestBytes (digest : Digest256) : List UInt8 := digest.toList.flatMap wordBytes

/-! ### SHAKE256, read to any length -/

/-- SHAKE256's first padding byte (FIPS 202, Sections 6.2 and B.2). -/
def shakePadFirst : UInt8 := 0x1F

/-- The rate of a state, its first 136 bytes: byte `8i + k` is byte `k` of lane `i`. -/
def rateBytes (state : KeccakState) : List UInt8 :=
  (List.range 17).flatMap fun i => wordBytes (lane state i)

/-- Squeezing: the rate of the state, then `more` times the permutation and the rate of the new
state. -/
def squeeze : (more : Nat) → KeccakState → List (List UInt8)
  | 0, state => [rateBytes state]
  | more + 1, state => rateBytes state :: squeeze more (keccakF1600 state)

/-- SHAKE256 read to `outputBytes` bytes: absorb the padded message, squeeze
`(outputBytes - 1) / 136 + 1` blocks and keep their first `outputBytes` bytes. -/
def shake256 (data : List UInt8) (outputBytes : Nat) : List UInt8 :=
  let state := absorb shakePadFirst (data.length / rate) (Vector.replicate 25 0) data
  (squeeze ((outputBytes - 1) / rate) state).flatten.take outputBytes

end LeanKey.Keccak
