/-
  LeanKey.Scheme: the message digest, key generation, signing and verification of leanSphincs.

  Port of the last part of `formal/Scheme/Spec.lean` of ethereum/lean-sphincs at
  86b9b9b59cb34ffb167fa28fb883d322c7a8bb67. Each definition keeps the upstream name and body, with
  `Perm` fixed to Keccak-f[1600] (see `LeanKey.Params`). `scheme`, the model's signature scheme, is
  not ported: it is a `noncomputable` definition over the oracle model.
-/

import LeanKey.Fors

namespace LeanKey

/-! ### The digest of a message: FIPS 205's `H_msg` -/

/-- The leaf of the hypertree (28 bits, the bottom layer lowest) and the `K` FORS indices. -/
def digest (R P root m : Bytes) : Nat × List Nat :=
  let d := keccak256 (R ++ P ++ root ++ FRAME ++ m)
  let bits := toNat (d.take 20)
  let index := toNat ((d.drop 20).take 3) % 2 ^ 23 * 2 ^ 5 + (d.getD 23 0).toNat % 2 ^ 5
  (index, (List.range K).map fun c => bits / 2 ^ (160 - A * (c + 1)) % 2 ^ A)

/-- `(tree, leaf)` of the index at a layer. -/
def position (index layer : Nat) : Nat × Nat :=
  let e := index / 2 ^ (LAYERS.take layer).sum
  (e / 2 ^ LAYERS.getD layer 0, e % 2 ^ LAYERS.getD layer 0)

/-! ### Key generation, signing, verification -/

/-- The secret key: the seed, the public parameter, the randomizer's secret, the root, the profile,
the kept part of the top tree and the surrogates above it. -/
structure SecretKey where
  S : Bytes
  P : Bytes
  prf : Bytes
  root : Bytes
  b : Nat
  kept : List (List Bytes)
  surrogates : List Bytes

/-- The key of the seed `S` whose signer keeps the first `2^b` leaves of the top tree: the nodes of
the rest of the top tree are replaced by surrogates, so `b` changes the public key `P || root`. -/
def keygen (S : Bytes) (b : Nat) : Bytes × SecretKey :=
  let o := shake256 (TAG ++ List.replicate 6 0 ++ be 1 b ++ adrs 0 0 KEYS ++ S) (N + 32)
  let P := o.take N
  let prf := o.drop N
  let node := treeNode P 2 0
  let leaves := (List.range (2 ^ b)).map fun j => wotsPk P S 2 0 j
  let kept := merkle node b leaves
  let surrogates := if b < 18 then secrets P S (18 - b) (adrs 2 0 SURROGATE) else []
  let root := surrogates.zipIdx.foldl (fun root (surrogate, j) =>
      node (b + j + 1) 0 (root ++ surrogate)) ((kept.getD b []).getD 0 [])
  (P ++ root, ⟨S, P, prf, root, b, kept, surrogates⟩)

/-- The first randomizer from `R` on (big-endian, modulo `2^(8 N)`) whose index lands in the kept
leaves, with its index and FORS indices, in `attempts` tries. -/
def randomizer (sk : SecretKey) (m : Bytes) :
    (attempts R : Nat) → Option (Bytes × Nat × List Nat)
  | 0, _ => none
  | attempts + 1, R =>
      let (index, indices) := digest (be N R) sk.P sk.root m
      if (position index 2).2 < 2 ^ sk.b then some (be N R, index, indices)
      else randomizer sk m attempts ((R + 1) % 2 ^ (8 * N))

/-- The signature of one layer (`M` is what its one-time key signs) and the root of its tree. -/
def signLayer (sk : SecretKey) (index layer : Nat) (M : Bytes) : Option (Bytes × Bytes) :=
  let (tree, leaf) := position index layer
  match wotsSign sk.P sk.S layer tree leaf M with
  | none => none
  | some wots =>
    if layer < 2 then
      -- a lower tree is rebuilt
      let height := LAYERS.getD layer 0
      let leaves := (List.range (2 ^ height)).map fun j => wotsPk sk.P sk.S layer tree j
      let levels := merkle (treeNode sk.P layer tree) height leaves
      let path := (List.range height).map fun z =>
        (levels.getD z []).getD ((leaf / 2 ^ z).xor 1) []
      some (wots ++ path.flatten, (levels.getD height []).getD 0 [])
    else
      let path := (List.range sk.b).map fun z =>
        (sk.kept.getD z []).getD ((leaf / 2 ^ z).xor 1) []
      some (wots ++ path.flatten ++ sk.surrogates.flatten, sk.root)

def sign (sk : SecretKey) (m : Bytes) : Option Bytes :=
  if m.length ≠ MSG_LEN then none else
    let o := keccak256 (sk.prf ++ sk.P ++ FRAME ++ m)
    match randomizer sk m ATTEMPTS (toNat (o.take N)) with
    | none => none
    | some (R, index, indices) =>
      let (tree, leaf) := position index 0
      let (M, fors) := forsSign sk.P sk.S tree leaf indices
      match signLayer sk index 0 M with
      | none => none
      | some (sig0, M) =>
        match signLayer sk index 1 M with
        | none => none
        | some (sig1, M) =>
          match signLayer sk index 2 M with
          | none => none
          | some (sig2, _) => some (R ++ fors ++ sig0 ++ sig1 ++ sig2)

/-- One layer of the verifier: the root that the layer's signature `sig` reaches from `M`. -/
def verifyLayer (P : Bytes) (index layer : Nat) (M sig : Bytes) : Option Bytes :=
  let (tree, leaf) := position index layer
  match wotsPkFromSig P layer tree leaf M (sig.take (4 + V * N)) with
  | none => none
  | some pk => some (climb (treeNode P layer tree) pk leaf (chunks (sig.drop (4 + V * N)) N))

def verify (pk m sig : Bytes) : Bool :=
  if pk.length ≠ 2 * N ∨ m.length ≠ MSG_LEN ∨ sig.length ≠ SIG then false else
    let P := pk.take N
    let root := pk.drop N
    let (index, indices) := digest (sig.take N) P root m
    let (tree, leaf) := position index 0
    let M := forsPkFromSig P tree leaf indices ((sig.drop N).take (K * (A + 1) * N))
    let s0 := sig.drop (N + K * (A + 1) * N)
    match verifyLayer P index 0 M (s0.take (4 + V * N + 5 * N)) with
    | none => false
    | some M =>
      let s1 := s0.drop (4 + V * N + 5 * N)
      match verifyLayer P index 1 M (s1.take (4 + V * N + 5 * N)) with
      | none => false
      | some M =>
        let s2 := s1.drop (4 + V * N + 5 * N)
        match verifyLayer P index 2 M s2 with
        | none => false
        | some M => decide (M = root)

end LeanKey
