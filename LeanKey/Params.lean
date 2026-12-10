/-
  LeanKey.Params: the parameters of leanSphincs, its byte encodings and its keyed hashes.

  Port of the first part of `formal/Scheme/Spec.lean` of ethereum/lean-sphincs at
  86b9b9b59cb34ffb167fa28fb883d322c7a8bb67. Each definition keeps the upstream name and body. One
  change: the permutation oracle of `Perm` is fixed to Keccak-f[1600] of `LeanKey.Keccak`, so every
  definition is a pure function (no oracle monad, no Mathlib).
-/

import LeanKey.Keccak

namespace LeanKey

abbrev Bytes := List UInt8

/-! ### Parameters -/

/-- The bytes of a hash value. -/
def N : Nat := 18
/-- The heights of the three layers of trees, the bottom layer first: 28 in all. -/
def LAYERS : List Nat := [5, 5, 18]
/-- FORS: `K` trees of height `A`. -/
def K : Nat := 16
def A : Nat := 10
/-- WOTS+C: `V` chains of `W` positions, digits of sum `T`. -/
def V : Nat := 36
def W : Nat := 16
def T : Nat := 340
/-- The bytes of a message. -/
def MSG_LEN : Nat := 36
/-- The bytes of a signature: 5,646. -/
def SIG : Nat := N + K * (A + 1) * N + (LAYERS.map fun h => 4 + V * N + h * N).sum
/-- The two searches of the signer stop after this many attempts. -/
def ATTEMPTS : Nat := 2 ^ 32

/-- A pruning profile: the signer keeps the first `2^b` leaves of the top tree. -/
inductive Profile where
  | standard
  | automated
deriving DecidableEq

def Profile.b : Profile → Nat
  | .standard => 10
  | .automated => 18

/-- The signatures a key may make. -/
def Profile.limit : Profile → Nat
  | .standard => 340_000
  | .automated => 32_610_000

def TAG : Bytes := "leanSPHINCS".toUTF8.toList
/-- The context of a message, 40 bytes: the parameter set. -/
def CONTEXT : Bytes := "leanSPHINCS:n18:h5.5.18:k16a10w16v36T340".toUTF8.toList
/-- FIPS 205's framing of a message under a context: `0x00 || len(CONTEXT) || CONTEXT`. -/
def FRAME : Bytes := [0x00, 0x28] ++ CONTEXT

/-! ### Address types: 0 to 6 are FIPS 205's -/

def CHAIN : Nat := 0
def WOTS_PK : Nat := 1
def TREE : Nat := 2
def FORS_TREE : Nat := 3
def FORS_ROOTS : Nat := 4
def WOTS_PRF : Nat := 5
def FORS_PRF : Nat := 6
def ENCODING : Nat := 7
def SURROGATE : Nat := 8
def KEYS : Nat := 9

/-! ### Hashes -/

/-- Keccak-256. -/
def keccak256 (data : Bytes) : Bytes := Keccak.digestBytes (Keccak.keccak256 data)

/-- SHAKE256, read to `length` bytes. -/
def shake256 (data : Bytes) (length : Nat) : Bytes := Keccak.shake256 data length

/-- `x` on `width` bytes, big-endian. -/
def be (width x : Nat) : Bytes :=
  (List.range width).reverse.map fun i => (x / 256 ^ i).toUInt8

/-- The number of a byte string, big-endian. -/
def toNat (x : Bytes) : Nat := x.foldl (fun n byte => 256 * n + byte.toNat) 0

/-- `x` cut into consecutive blocks of `size` bytes; the last block holds the remainder. Upstream
uses Batteries `List.toChunks`, which is not in Lean core; this is a reimplementation with no
equivalence proof. It agrees with `toChunks` for every size the scheme uses (checked by the KATs
and by an external comparison over lengths 0 to 450 and sizes 1 to 40); it differs at size 0,
which the scheme never uses. -/
def chunks (x : Bytes) (size : Nat) : List Bytes :=
  if size = 0 then [] else
  (List.range ((x.length + size - 1) / size)).map fun i => (x.drop (i * size)).take size

/-- The 22-byte compressed address of FIPS 205 (`ADRSc`, Section 11.2): layer (1 byte), tree (8),
type (1), then the key pair and two words (4 each), big-endian. -/
def adrs (layer tree typ : Nat) (keypair word2 word3 : Nat := 0) : Bytes :=
  be 1 layer ++ be 8 tree ++ be 1 typ ++ be 4 keypair ++ be 4 word2 ++ be 4 word3

def th (P address x : Bytes) : Bytes := (keccak256 (P ++ address ++ x)).take N

/-- `count` secrets from one SHAKE256 call, `N` bytes each, in order. -/
def secrets (P S : Bytes) (count : Nat) (address : Bytes) : List Bytes :=
  chunks (shake256 (P ++ address ++ S) (count * N)) N

end LeanKey
