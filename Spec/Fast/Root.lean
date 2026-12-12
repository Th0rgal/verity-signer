import Spec.Fast.Tree
import Spec.Fast.Inputs
import Spec.Fast.Search

namespace Spec.Fast

open LeanKey.Fast LeanKey.Keccak
open LeanKey (Bytes N chunks treeNode)

def RootFrame (s result : Buf) : Prop :=
  ∀ pos, 400 ≤ pos → (pos < 482 ∨ 500 ≤ pos) → (pos < 610 ∨ 628 ≤ pos) →
    (pos < 700 ∨ 776 ≤ pos) → at_ result pos = at_ s pos

def rootStep (pub root : Bytes) (item : Bytes × Nat) :=
  treeNode pub 2 0 (10 + item.2 + 1) 0 (root ++ item.1)

theorem root_step (s : Buf) (index : UInt32) (small : index < 8) :
    let tagged := address s 2 0 2 0 (11 + index) 0
    let staged := copy (copy tagged 610 740 18) (3900 + 18 * index) 758 18
    let result := hashAt staged 700 76 610
    bytesAt result 610 18 = rootStep (bytesAt s 432 18) (bytesAt s 610 18)
      (bytesAt s (3900 + 18 * index.toNat) 18, index.toNat) ∧ RootFrame s result := by
  have limit := UInt32.lt_iff_toNat_lt.mp small
  simp only [UInt32.reduceToNat] at limit
  let src := 3900 + 18 * index
  let tagged := address s 2 0 2 0 (11 + index) 0
  let staged := copy (copy tagged 610 740 18) src 758 18
  have offset : src.toNat = 3900 + 18 * index.toNat := by
    simp only [src, UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat]; omega
  have level : (11 + index).toNat = 10 + index.toNat + 1 := by
    simp only [UInt32.toNat_add, UInt32.reduceToNat]; omega
  have tag := address_writes s 2 0 2 0 (11 + index) 0
  have first := copy_spec tagged 610 740 18 (by decide) (by decide) (by decide)
  have second := copy_spec (copy tagged 610 740 18) src 758 18
    (by unfold arena; simp; omega) (by decide) (.inr (by simp; omega))
  simp only [UInt32.reduceToNat] at first second tag
  have full := tag.append (first.append second rfl) rfl
  have input : Window 700 76 := by unfold Window; decide
  have output : Window 610 18 := by unfold Window; decide
  have hash := hashWork_keccak staged input output (by decide)
  simp only [UInt32.reduceToNat] at hash
  constructor
  · rw [hashAt, hash, show 76 = 40 + (18 + 18) by rfl, full.bytes,
      first.out.bytesAt (by omega) (.inr (by omega)), tag.out.bytesAt (by decide) (.inl (by decide)),
      tag.out.bytesAt (by omega) (.inr (by omega)), level, offset]
    rfl
  · intro pos min _ root scratch
    exact (hashWork_frame staged 1 input output pos min root).trans (full.frame pos scratch)

theorem extend_root (s : Buf) (index : UInt32) (nodes : List Bytes)
    (count : index.toNat + nodes.length = 8)
    (input : chunks (bytesAt s (3900 + 18 * index.toNat) (18 * nodes.length)) N = nodes) :
    bytesAt (extendRoot s index) 482 18 =
      (nodes.zipIdx index.toNat).foldl (rootStep (bytesAt s 432 18)) (bytesAt s 610 18) ∧
      RootFrame s (extendRoot s index) := by
  induction nodes generalizing s index with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at count
    have done : ¬ index < 8 := by rw [UInt32.lt_iff_toNat_lt, count]; decide
    rw [extendRoot, dite_eq_right done]
    have saved := copy_spec s 610 482 18 (by decide) (by decide) (by decide)
    exact ⟨saved.bytes, fun pos _ outside _ _ => saved.frame pos outside⟩
  | cons node rest prior =>
    rw [List.length_cons] at count input
    have small : index < 8 := by rw [UInt32.lt_iff_toNat_lt]; simp; omega
    have inc : (index + 1).toNat = index.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
    let tagged := address s 2 0 2 0 (11 + index) 0
    let mid := hashAt (copy (copy tagged 610 740 18) (3900 + 18 * index) 758 18) 700 76 610
    obtain ⟨value, frame⟩ := root_step s index small
    rw [show 18 * (rest.length + 1) = 18 + 18 * rest.length by omega, bytesAt_add,
      LeanKey.Spec.Correct.chunks_append (by decide) (by rw [bytesAt_length]; rfl)] at input
    obtain ⟨first, tail⟩ := List.cons.inj input
    have pub : bytesAt mid 432 18 = bytesAt s 432 18 :=
      bytesAt_congr fun pos left right => frame pos (by omega) (by omega) (by omega) (by omega)
    have next : chunks (bytesAt mid (3900 + 18 * (index + 1).toNat) (18 * rest.length)) N = rest := by
      rw [show 3900 + 18 * (index + 1).toNat = 3900 + 18 * index.toNat + 18 by omega,
        bytesAt_congr (s := s) (fun pos left _ => frame pos (by omega) (by omega) (by omega) (by omega)), tail]
    obtain ⟨result, keep⟩ := prior mid (index + 1) (by omega) next
    rw [extendRoot, dite_eq_left small]
    constructor
    · rw [result, pub, inc, value, first, List.zipIdx_cons, List.foldl_cons]
    · intro pos min dest root scratch
      exact (keep pos min dest root scratch).trans (frame pos min dest root scratch)

def keyPrefix (s : Buf) :=
  let tagged := address (store s 646 0) 0 0 9 0 0 0
  let name := put32 (put32 tagged 700 0x6c65616e) 704 0x53504849
  let padded := put32 (put32 name 708 0x4e435300) 712 0
  store (store padded 716 0) 717 10

def expandKey (s : Buf) := shakeAt (copy (keyPrefix s) 400 740 32) 700 72 432 50

theorem key_prefix (s : Buf) :
    Writes (address (store s 646 0) 0 0 9 0 0 0) (keyPrefix s) 700 18
      (LeanKey.TAG ++ List.replicate 6 0 ++ LeanKey.be 1 10) := by
  have first := put32_writes (address (store s 646 0) 0 0 9 0 0 0) 700 0x6c65616e (by decide)
  have name := first.append (put32_writes _ 704 0x53504849 (by decide)) rfl
  have last := name.append (put32_writes _ 708 0x4e435300 (by decide)) rfl
  have padded := last.append (put32_writes _ 712 0 (by decide)) rfl
  have extra := padded.append (store_writes _ 716 0 (by decide)) rfl
  have done := extra.append (store_writes _ 717 10 (by decide)) rfl
  exact done.recode (by decide +kernel)

theorem expand_key (s : Buf) :
    let sk := (LeanKey.keygen (bytesAt s 400 32) 10).2
    bytesAt (expandKey s) 432 18 = sk.P ∧ bytesAt (expandKey s) 450 32 = sk.prf ∧
      at_ (expandKey s) 646 = 0 ∧
      ∀ pos, 400 ≤ pos → (pos < 432 ∨ 482 ≤ pos) → pos ≠ 646 → (pos < 700 ∨ 772 ≤ pos) →
        at_ (expandKey s) pos = at_ s pos := by
  let staged := copy (keyPrefix s) 400 740 32
  have flag := store_writes s 646 0 (by decide)
  have tag := address_writes (store s 646 0) 0 0 9 0 0 0
  have header := key_prefix s
  have copied := copy_spec (keyPrefix s) 400 740 32 (by decide) (by decide) (by decide)
  simp only [UInt32.reduceToNat] at flag copied
  have input : Window 700 72 := by unfold Window; decide
  have output : Window 432 50 := by unfold Window; decide
  have digest := shakeAt_spec staged input output
  simp only [UInt32.reduceToNat] at digest
  have seed : bytesAt (keyPrefix s) 400 32 = bytesAt s 400 32 := by
    rw [header.out.bytesAt (by decide) (.inl (by decide)), tag.out.bytesAt (by decide) (.inl (by decide)),
      flag.out.bytesAt (by decide) (.inl (by decide))]
  have data : bytesAt staged 700 72 = LeanKey.TAG ++ List.replicate 6 0 ++ LeanKey.be 1 10 ++
      LeanKey.adrs 0 0 LeanKey.KEYS ++ bytesAt s 400 32 := by
    rw [show 72 = 40 + 32 by rfl, bytesAt_add, copied.out.bytesAt (by decide) (.inl (by decide)),
      show 700 + 40 = 740 by rfl, copied.bytes, seed, show 40 = 18 + 22 by rfl, bytesAt_add,
      header.bytes, header.out.bytesAt (by decide) (.inr (by decide)), show 700 + 18 = 718 by rfl,
      address_bytes]
    rfl
  rw [data, show 50 = 18 + 32 by rfl, bytesAt_add] at digest
  have keep (pos : Nat) (min : 400 ≤ pos) (outside : pos < 432 ∨ 482 ≤ pos)
      (scratch : pos < 700 ∨ 772 ≤ pos) : at_ (expandKey s) pos = at_ (store s 646 0) pos :=
    (hashWork_frame staged 31 input output pos min outside).trans ((copied.frame pos (by omega)).trans
      ((header.frame pos (by omega)).trans (tag.frame pos (by omega))))
  refine ⟨?_, ?_, ?_, fun pos min outside other scratch =>
    (keep pos min outside scratch).trans (flag.frame pos (by omega))⟩
  · have taken := congrArg (List.take 18) digest
    rw [List.take_left' (bytesAt_length _ _ _)] at taken
    exact taken
  · have dropped := congrArg (List.drop 18) digest
    rw [List.drop_left' (bytesAt_length _ _ _)] at dropped
    exact dropped
  · rw [keep 646 (by decide) (.inr (by decide)) (.inl (by decide)), store_at _ _ _ (by decide)]
    rfl

theorem chunk_bytes (s : Buf) (off count : Nat) :
    (chunks (bytesAt s off (18 * count)) N).flatten = bytesAt s off (18 * count) := by
  induction count generalizing off with
  | zero =>
    have empty : bytesAt s off (18 * 0) = [] := by simp [bytesAt]
    rw [empty]; decide
  | succ count prior =>
    rw [show 18 * (count + 1) = 18 + 18 * count by omega, bytesAt_add,
      LeanKey.Spec.Correct.chunks_append (by decide) (by rw [bytesAt_length]; rfl),
      List.flatten_cons, prior]

def addSurrogates (s : Buf) :=
  shakeAt (copy (address s 2 0 8 0 0 0) 400 740 32) 700 72 3900 144

theorem add_surrogates (s : Buf) :
    let result := extendRoot (addSurrogates s) 0
    let nodes := LeanKey.secrets (bytesAt s 432 18) (bytesAt s 400 32) 8
      (LeanKey.adrs 2 0 LeanKey.SURROGATE)
    bytesAt result 482 18 = nodes.zipIdx.foldl (rootStep (bytesAt s 432 18)) (bytesAt s 610 18) ∧
    bytesAt result 3900 144 = nodes.flatten ∧
    ∀ pos, 400 ≤ pos → (pos < 482 ∨ 500 ≤ pos) → (pos < 610 ∨ 628 ≤ pos) →
      (pos < 700 ∨ 776 ≤ pos) → (pos < 3900 ∨ 4044 ≤ pos) → at_ result pos = at_ s pos := by
  let mid := addSurrogates s
  let nodes := LeanKey.secrets (bytesAt s 432 18) (bytesAt s 400 32) 8 (LeanKey.adrs 2 0 LeanKey.SURROGATE)
  have size : nodes.length = 8 := (LeanKey.Spec.secrets_uniform _ _ 8 _).2
  have src : Window 700 72 := by unfold Window; decide
  have dst : Window 3900 144 := by unfold Window; decide
  have stream : chunks (bytesAt mid 3900 144) N = nodes :=
    congrArg (fun data => chunks data N) (secret_stream s 2 0 8 0 0 3900 144 dst)
  have tag := address_writes s 2 0 8 0 0 0
  have copied := copy_spec (address s 2 0 8 0 0 0) 400 740 32 (by decide) (by decide) (by decide)
  simp only [UInt32.reduceToNat] at copied
  have keep (pos : Nat) (min : 400 ≤ pos) (work : pos < 700 ∨ 776 ≤ pos)
      (outside : pos < 3900 ∨ 4044 ≤ pos) : at_ mid pos = at_ s pos :=
    (hashWork_frame _ 31 src dst pos min outside).trans
      ((copied.frame pos (by omega)).trans (tag.frame pos (by omega)))
  obtain ⟨root, frame⟩ := extend_root mid 0 nodes (by simp [size]) (by rw [size]; exact stream)
  have pub : bytesAt mid 432 18 = bytesAt s 432 18 :=
    bytesAt_congr fun pos left right => keep pos (by omega) (by omega) (by omega)
  have start : bytesAt mid 610 18 = bytesAt s 610 18 :=
    bytesAt_congr fun pos left right => keep pos (by omega) (by omega) (by omega)
  rw [pub, start] at root
  refine ⟨root, ?_, fun pos min dest temp work outside =>
    (frame pos min dest temp work).trans (keep pos min work outside)⟩
  have saved : bytesAt (extendRoot mid 0) 3900 144 = bytesAt mid 3900 144 :=
    bytesAt_congr fun pos left _ => frame pos (by omega) (by omega) (by omega) (by omega)
  exact saved.trans ((chunk_bytes mid 3900 8).symm.trans (congrArg List.flatten stream))

structure KeyLayout (result : Buf) (sk : LeanKey.SecretKey) : Prop where
  seed : bytesAt result 400 32 = sk.S
  pub : bytesAt result 432 18 = sk.P
  prf : bytesAt result 450 32 = sk.prf
  root : bytesAt result 482 18 = sk.root
  nodes : bytesAt result 3900 144 = sk.surrogates.flatten
  kept : Packed result sk.kept 28648 0 10

theorem keygen_spec (s : Buf) :
    KeyLayout (keygenF s) (LeanKey.keygen (bytesAt s 400 32) 10).2 ∧
    at_ (keygenF s) 646 = 0 ∧ bytesAt (keygenF s) 500 36 = bytesAt s 500 36 := by
  let sk := (LeanKey.keygen (bytesAt s 400 32) 10).2
  let first := expandKey s
  let built := levelsF (leavesF first 2 0 28648 1024 0) 2 0 28648 1024 10 0
  obtain ⟨pub, prf, flag, initial⟩ := expand_key s
  have seed : bytesAt first 400 32 = bytesAt s 400 32 :=
    bytesAt_congr fun pos left right => initial pos left (by omega) (by omega) (by omega)
  obtain ⟨packed, root, tree⟩ := tree_spec first 2 0 28648 1024 10 (by decide) (by decide) (by decide)
  simp only [UInt32.reduceToNat] at packed root tree
  have levels : referenceTree first 2 0 1024 10 = sk.kept := by
    rw [referenceTree, leaves, seed, pub]
    rfl
  rw [levels] at packed root
  have fields (off len : Nat) (low : 400 ≤ off) (high : off + len ≤ 536) :
      bytesAt built off len = bytesAt first off len :=
    bytesAt_congr fun pos left right => tree pos (by omega) (by omega) (by omega) (by omega)
  obtain ⟨finalRoot, nodes, frame⟩ := add_surrogates built
  rw [fields 432 18 (by decide) (by decide), fields 400 32 (by decide) (by decide), pub, seed, root] at finalRoot
  rw [fields 432 18 (by decide) (by decide), fields 400 32 (by decide) (by decide), pub, seed] at nodes
  have saved (off len : Nat) (low : 400 ≤ off) (high : off + len ≤ 536)
      (free : off + len ≤ 482 ∨ 500 ≤ off) : bytesAt (keygenF s) off len = bytesAt first off len :=
    (bytesAt_congr fun pos left right => frame pos (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans (fields off len low high)
  refine ⟨⟨(saved 400 32 (by decide) (by decide) (by decide)).trans seed,
    (saved 432 18 (by decide) (by decide) (by decide)).trans pub,
    (saved 450 32 (by decide) (by decide) (by decide)).trans prf, finalRoot, nodes,
    packed.transfer (fun pos left _ => frame pos (by omega) (by omega) (by omega) (by omega) (by omega))⟩,
    ?_, ?_⟩
  · exact (frame 646 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((tree 646 (by decide) (by decide) (by decide) (by decide)).trans flag)
  · exact (saved 500 36 (by decide) (by decide) (by decide)).trans
      (bytesAt_congr fun pos left right => initial pos (by omega) (by omega) (by omega) (by omega))

theorem public_key (s : Buf) :
    bytesAt (keygenF s) 432 18 ++ bytesAt (keygenF s) 482 18 =
      (LeanKey.keygen (bytesAt s 400 32) 10).1 := by
  have layout := (keygen_spec s).1
  rw [layout.pub, layout.root]
  rfl

theorem keyed_selection (s : Buf) :
    let sk := (LeanKey.keygen (bytesAt s 400 32) 10).2
    let message := bytesAt s 500 36
    let initial := LeanKey.keccak256 (sk.prf ++ sk.P ++ LeanKey.FRAME ++ message)
    selected (randomizerF (keygenF s)) =
      LeanKey.randomizer sk message LeanKey.ATTEMPTS (LeanKey.toNat (initial.take N)) := by
  obtain ⟨layout, clean, preserved⟩ := keygen_spec s
  have result := randomizer_spec (keygenF s) (LeanKey.keygen (bytesAt s 400 32) 10).2 rfl clean
    layout.pub layout.prf layout.root
  rw [preserved] at result
  exact result

end Spec.Fast
