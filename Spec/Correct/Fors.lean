/-
  Spec.Correct.Fors: the FORS signature verifies to the FORS key that `forsSign` returns.
-/

import Spec.Correct.Merkle

namespace LeanKey.Spec.Correct

open LeanKey LeanKey.Spec

section
variable (P S : Bytes) (tree leaf : Nat)

/-- The secrets of FORS tree `c`. -/
def forsSk (c : Nat) : List Bytes := secrets P S (2 ^ A) (adrs 0 tree FORS_PRF leaf 0 (c * 2 ^ A))

/-- The levels of FORS tree `c`. -/
def forsLevels (c : Nat) : List (List Bytes) :=
  merkle (forsNode P tree leaf c) A ((forsSk P S tree leaf c).zipIdx.map fun (x, j) =>
    forsNode P tree leaf c 0 j x)

def forsRoot (sc : Nat × Nat) : Bytes := ((forsLevels P S tree leaf sc.2).getD A []).getD 0 []

def forsOpening (sc : Nat × Nat) : Bytes :=
  (forsSk P S tree leaf sc.2).getD sc.1 [] ++ (path (forsLevels P S tree leaf sc.2) sc.1 A).flatten

/-- The step of `forsSign`. -/
def forsStep' (acc : Bytes × Bytes) (sc : Nat × Nat) : Bytes × Bytes :=
  (acc.1 ++ forsRoot P S tree leaf sc, acc.2 ++ forsOpening P S tree leaf sc)

private theorem forsSign_eq' (indices : List Nat) :
    forsSign P S tree leaf indices =
      (th P (adrs 0 tree FORS_ROOTS leaf) (indices.zipIdx.foldl (forsStep' P S tree leaf) ([], [])).1,
        (indices.zipIdx.foldl (forsStep' P S tree leaf) ([], [])).2) := by
  unfold forsSign
  simp only [List.append_assoc]
  rfl

theorem forsStep_foldl : ∀ (L : List (Nat × Nat)) (acc : Bytes × Bytes),
    L.foldl (forsStep' P S tree leaf) acc =
      (acc.1 ++ (L.map (forsRoot P S tree leaf)).flatten,
        acc.2 ++ (L.map (forsOpening P S tree leaf)).flatten)
  | [], acc => by simp
  | sc :: L, acc => by
      rw [List.foldl_cons, forsStep_foldl L]
      simp [forsStep']

theorem forsLeaves_uniform (c : Nat) :
    Uniform N ((forsSk P S tree leaf c).zipIdx.map fun (x, j) => forsNode P tree leaf c 0 j x) :=
  uniform_map_on _ _ fun _ _ => th_length _ _ _

theorem forsLeaves_length (c : Nat) :
    ((forsSk P S tree leaf c).zipIdx.map fun (x, j) => forsNode P tree leaf c 0 j x).length = 2 ^ A := by
  simp [forsSk, (secrets_uniform P S (2 ^ A) _).2]

theorem forsOpening_parts (sc : Nat × Nat) (hs : sc.1 < 2 ^ A) :
    ((forsSk P S tree leaf sc.2).getD sc.1 []).length = N ∧
      Uniform N (path (forsLevels P S tree leaf sc.2) sc.1 A) := by
  have hsk := secrets_uniform P S (2 ^ A) (adrs 0 tree FORS_PRF leaf 0 (sc.2 * 2 ^ A))
  refine ⟨getD_length hsk.1 (by rw [hsk.2]; exact hs), ?_⟩
  exact path_uniform _ (fun _ _ _ => th_length _ _ _) A _ (forsLeaves_uniform P S tree leaf sc.2)
    (forsLeaves_length P S tree leaf sc.2) sc.1 hs

theorem forsOpening_length (sc : Nat × Nat) (hs : sc.1 < 2 ^ A) :
    (forsOpening P S tree leaf sc).length = (A + 1) * N := by
  have hp := forsOpening_parts P S tree leaf sc hs
  have hpath : (path (forsLevels P S tree leaf sc.2) sc.1 A).length = A := by simp [path]
  rw [forsOpening, List.length_append, hp.1, flatten_uniform hp.2, hpath, Nat.succ_mul,
    Nat.add_comm]

/-- One FORS tree: the verifier's root from an opening is the signer's root. -/
theorem fors_tree (sc : Nat × Nat) (hs : sc.1 < 2 ^ A) :
    climb (forsNode P tree leaf sc.2)
      (forsNode P tree leaf sc.2 0 sc.1 ((forsOpening P S tree leaf sc).take N)) sc.1
      (chunks ((forsOpening P S tree leaf sc).drop N) N) = forsRoot P S tree leaf sc := by
  have hp := forsOpening_parts P S tree leaf sc hs
  have htake : (forsOpening P S tree leaf sc).take N = (forsSk P S tree leaf sc.2).getD sc.1 [] := by
    rw [forsOpening, List.take_left' hp.1]
  have hdrop : chunks ((forsOpening P S tree leaf sc).drop N) N =
      path (forsLevels P S tree leaf sc.2) sc.1 A := by
    rw [forsOpening, List.drop_left' hp.1, chunks_flatten (by decide) hp.2]
  have hsk := secrets_uniform P S (2 ^ A) (adrs 0 tree FORS_PRF leaf 0 (sc.2 * 2 ^ A))
  have hleaf : forsNode P tree leaf sc.2 0 sc.1 ((forsSk P S tree leaf sc.2).getD sc.1 []) =
      ((forsSk P S tree leaf sc.2).zipIdx.map fun (x, j) => forsNode P tree leaf sc.2 0 j x).getD
        sc.1 [] := by
    rw [getD_map_zipIdx _ [] [] _ 0 sc.1 (by rw [forsSk, hsk.2]; exact hs), Nat.zero_add]
  rw [htake, hdrop, hleaf]
  exact climb_root _ (fun _ _ _ => th_length _ _ _) A _ (forsLeaves_uniform P S tree leaf sc.2)
    (forsLeaves_length P S tree leaf sc.2) sc.1 hs

/-- FORS correctness: the verifier recovers the FORS key from the FORS signature. -/
theorem fors_correct (indices : List Nat) (hb : ∀ s ∈ indices, s < 2 ^ A) :
    forsPkFromSig P tree leaf indices (forsSign P S tree leaf indices).2 =
      (forsSign P S tree leaf indices).1 := by
  rw [forsSign_eq', forsStep_foldl]
  simp only [List.nil_append]
  have hu : Uniform ((A + 1) * N) (indices.zipIdx.map (forsOpening P S tree leaf)) :=
    uniform_map_on _ _ fun p hp => forsOpening_length P S tree leaf p (hb p.1 (mem_zipIdx_fst hp))
  unfold forsPkFromSig
  rw [chunks_flatten (by decide) hu, zip_zipIdx_map]
  refine congrArg (fun l => th P (adrs 0 tree FORS_ROOTS leaf) (List.flatten l))
    (List.map_congr_left fun p hp => ?_)
  exact fors_tree P S tree leaf p (hb p.1 (mem_zipIdx_fst hp))

end

end LeanKey.Spec.Correct
