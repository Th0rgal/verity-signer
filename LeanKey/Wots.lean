/-
  LeanKey.Wots: Merkle trees and WOTS+C, the one-time keys of the hypertree.

  Port of the middle part of `formal/Scheme/Spec.lean` of ethereum/lean-sphincs at
  86b9b9b59cb34ffb167fa28fb883d322c7a8bb67. Each definition keeps the upstream name and body, with
  `Perm` fixed to Keccak-f[1600] (see `LeanKey.Params`).
-/

import LeanKey.Params

namespace LeanKey

/-! ### Trees -/

/-- The levels of a tree of height `height`, leaves first; `node z i x` hashes the two children `x`
of node `i` at height `z`. -/
def merkle (node : Nat → Nat → Bytes → Bytes) :
    (height : Nat) → List Bytes → List (List Bytes)
  | 0, leaves => [leaves]
  | height + 1, leaves =>
      let levels := merkle node height leaves
      let low := levels.getLastD []
      let high := (List.range (low.length / 2)).map fun i =>
        node (height + 1) i (low.getD (2 * i) [] ++ low.getD (2 * i + 1) [])
      levels ++ [high]

/-- The root from a leaf and its siblings. -/
def climb (node : Nat → Nat → Bytes → Bytes) (value : Bytes) (index : Nat) (path : List Bytes) :
    Bytes :=
  path.zipIdx.foldl (fun value (sibling, z) =>
    node (z + 1) (index / 2 ^ (z + 1))
      (if index / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value)) value

/-! ### WOTS+C: a one-time key of `V` chains, at `(layer, tree, leaf)` -/

def chain (P : Bytes) (layer tree leaf i : Nat) (value : Bytes) (start stop : Nat) : Bytes :=
  (List.range' start (stop - start)).foldl
    (fun value j => th P (adrs layer tree CHAIN leaf i j) value) value

/-- The `V` digits of what a one-time key signs, 4 bits each, most significant first. -/
def digits (P : Bytes) (layer tree leaf : Nat) (M counter : Bytes) : List Nat :=
  let h := toNat (keccak256 (P ++ adrs layer tree ENCODING leaf ++ M ++ counter))
  (List.range V).map fun i => h / 2 ^ (256 - 4 * (i + 1)) % 16

def wotsSecrets (P S : Bytes) (layer tree leaf : Nat) : List Bytes :=
  secrets P S V (adrs layer tree WOTS_PRF leaf)

def wotsPk (P S : Bytes) (layer tree leaf : Nat) : Bytes :=
  let starts := wotsSecrets P S layer tree leaf
  let ends := starts.zipIdx.map fun (x, i) => chain P layer tree leaf i x 0 (W - 1)
  th P (adrs layer tree WOTS_PK leaf) ends.flatten

/-- The least counter from `c` on whose digits sum to `T`, with the digits, in `attempts` tries. -/
def wotsCounter (P : Bytes) (layer tree leaf : Nat) (M : Bytes) :
    (attempts c : Nat) → Option (Nat × List Nat)
  | 0, _ => none
  | attempts + 1, c =>
      let x := digits P layer tree leaf M (be 4 c)
      if x.sum = T then some (c, x) else wotsCounter P layer tree leaf M attempts (c + 1)

def wotsSign (P S : Bytes) (layer tree leaf : Nat) (M : Bytes) : Option Bytes :=
  match wotsCounter P layer tree leaf M ATTEMPTS 0 with
  | none => none
  | some (c, x) =>
      let starts := wotsSecrets P S layer tree leaf
      let values := starts.zipIdx.map fun (start, i) =>
        chain P layer tree leaf i start 0 (x.getD i 0)
      some (be 4 c ++ values.flatten)

def wotsPkFromSig (P : Bytes) (layer tree leaf : Nat) (M sig : Bytes) : Option Bytes :=
  let x := digits P layer tree leaf M (sig.take 4)
  if x.sum ≠ T then none else
    let ends := (chunks (sig.drop 4) N).zipIdx.map fun (value, i) =>
      chain P layer tree leaf i value (x.getD i 0) (W - 1)
    some (th P (adrs layer tree WOTS_PK leaf) ends.flatten)

def treeNode (P : Bytes) (layer tree : Nat) : Nat → Nat → Bytes → Bytes :=
  fun z i x => th P (adrs layer tree TREE 0 z i) x

end LeanKey
