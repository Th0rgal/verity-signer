/-
  LeanKey.Fors: FORS, the `K` trees of `2^A` secrets under one leaf of the bottom layer.

  Port of the FORS part of `formal/Scheme/Spec.lean` of ethereum/lean-sphincs at
  86b9b9b59cb34ffb167fa28fb883d322c7a8bb67. Each definition keeps the upstream name and body, with
  `Perm` fixed to Keccak-f[1600] (see `LeanKey.Params`).
-/

import LeanKey.Wots

namespace LeanKey

/-! ### FORS: `K` trees of `2^A` secrets under the leaf `(tree, leaf)` of the bottom layer -/

def forsNode (P : Bytes) (tree leaf c : Nat) : Nat → Nat → Bytes → Bytes :=
  fun z i x => th P (adrs 0 tree FORS_TREE leaf z (c * 2 ^ (A - z) + i)) x

/-- The FORS key and its signature: tree `c` opens its secret `indices[c]`. -/
def forsSign (P S : Bytes) (tree leaf : Nat) (indices : List Nat) : Bytes × Bytes :=
  let step (acc : Bytes × Bytes) (sc : Nat × Nat) : Bytes × Bytes :=
    let roots := acc.1
    let sig := acc.2
    let s := sc.1
    let c := sc.2
    let node := forsNode P tree leaf c
    let sk := secrets P S (2 ^ A) (adrs 0 tree FORS_PRF leaf 0 (c * 2 ^ A))
    let leaves := sk.zipIdx.map fun (x, j) => node 0 j x
    let levels := merkle node A leaves
    let path := (List.range A).map fun z => (levels.getD z []).getD ((s / 2 ^ z).xor 1) []
    (roots ++ (levels.getD A []).getD 0 [], sig ++ sk.getD s [] ++ path.flatten)
  let (roots, sig) := indices.zipIdx.foldl step ([], [])
  (th P (adrs 0 tree FORS_ROOTS leaf) roots, sig)

def forsPkFromSig (P : Bytes) (tree leaf : Nat) (indices : List Nat) (sig : Bytes) : Bytes :=
  let roots := (indices.zip (chunks sig ((A + 1) * N))).zipIdx.map fun ((s, opening), c) =>
    let node := forsNode P tree leaf c
    let leafHash := node 0 s (opening.take N)
    climb node leafHash s (chunks (opening.drop N) N)
  th P (adrs 0 tree FORS_ROOTS leaf) roots.flatten

end LeanKey
