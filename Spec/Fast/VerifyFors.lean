import LeanKey.Fast.VerifyFors
import Spec.Fast.Opening
import Spec.Fast.VerifyForsIndex

namespace Spec.Fast

open LeanKey.Fast
open LeanKey (Bytes chunks N forsNode)

def VerifyForsFrame (s result : Buf) : Prop :=
  ∀ pos, 400 ≤ pos → (pos < 700 ∨ 776 ≤ pos) → (pos < 4096 ∨ 4114 ≤ pos) →
    at_ result pos = at_ s pos

theorem verifyFors_leaf (s : Buf) (tree leaf number opening : UInt32)
    (low : 23018 ≤ opening.toNat) (high : opening.toNat + 18 ≤ 26186) :
    let result := verifyForsLeaf s tree leaf number opening
    bytesAt result 4096 18 = LeanKey.th (bytesAt s 432 18)
      (LeanKey.adrs 0 tree.toNat 3 leaf.toNat 0 number.toNat) (bytesAt s opening.toNat 18) ∧
      VerifyForsFrame s result := by
  let header := address s 0 tree 3 leaf 0 number
  let ready := copy header opening 740 18
  have tag := address_writes s 0 tree 3 leaf 0 number
  have data := copy_spec header opening 740 18 (by unfold arena; simp; omega)
    (by decide) (.inr (by simp; omega))
  simp only [UInt32.reduceToNat] at tag data
  have full := tag.append data rfl
  have input : Window 700 58 := by unfold Window; decide
  have output : Window 4096 18 := by unfold Window; decide
  have hash := hashWork_keccak ready input output (by decide)
  simp only [UInt32.reduceToNat] at hash
  constructor
  · rw [verifyForsLeaf, hashAt, hash, show 58 = 40 + 18 by rfl, full.bytes,
      tag.out.bytesAt (by omega) (.inr (by omega))]
    rfl
  · intro pos min scratch dest
    exact (hashWork_frame ready 1 input output pos min dest).trans (full.frame pos (by omega))

theorem verifyFors_parent (s : Buf) (tree leaf level number left right : UInt32)
    (leftLow : 4096 ≤ left.toNat) (leftHigh : left.toNat + 18 ≤ 26186)
    (rightLow : 4096 ≤ right.toNat) (rightHigh : right.toNat + 18 ≤ 26186) :
    let result := verifyForsParent s tree leaf level number left right
    bytesAt result 4096 18 = LeanKey.th (bytesAt s 432 18)
      (LeanKey.adrs 0 tree.toNat 3 leaf.toNat level.toNat number.toNat)
      (bytesAt s left.toNat 18 ++ bytesAt s right.toNat 18) ∧ VerifyForsFrame s result := by
  let header := address s 0 tree 3 leaf level number
  let ready := copy (copy header left 740 18) right 758 18
  have tag := address_writes s 0 tree 3 leaf level number
  have first := copy_spec header left 740 18 (by unfold arena; simp; omega)
    (by decide) (.inr (by simp; omega))
  have second := copy_spec (copy header left 740 18) right 758 18 (by unfold arena; simp; omega)
    (by decide) (.inr (by simp; omega))
  simp only [UInt32.reduceToNat] at tag first second
  have full := tag.append (first.append second rfl) rfl
  have input : Window 700 76 := by unfold Window; decide
  have output : Window 4096 18 := by unfold Window; decide
  have hash := hashWork_keccak ready input output (by decide)
  simp only [UInt32.reduceToNat] at hash
  constructor
  · rw [verifyForsParent, hashAt, hash, show 76 = 40 + (18 + 18) by rfl, full.bytes,
      first.out.bytesAt (by omega) (.inr (by omega)), tag.out.bytesAt (by omega) (.inr (by omega)),
      tag.out.bytesAt (by omega) (.inr (by omega))]
    rfl
  · intro pos min scratch dest
    exact (hashWork_frame ready 1 input output pos min dest).trans (full.frame pos scratch)

def verifyForsStep (pub : Bytes) (tree leaf column selected : Nat) (value : Bytes) (item : Bytes × Nat) :=
  forsNode pub tree leaf column (item.2 + 1) (selected / 2 ^ (item.2 + 1))
    (if selected / 2 ^ item.2 % 2 = 0 then value ++ item.1 else item.1 ++ value)

def verifyForsNext (s : Buf) (tree leaf column selected path height : UInt32) :=
  let parent := (column * 1024 + selected) >>> (height + 1)
  if (selected >>> height) &&& 1 = 0 then
    verifyForsParent s tree leaf (height + 1) parent 4096 path
  else verifyForsParent s tree leaf (height + 1) parent path 4096

theorem verifyFors_next (s : Buf) (tree leaf column selected path height : UInt32)
    (col : column < 16) (sel : selected < 1024) (more : height < 10)
    (low : 23018 ≤ path.toNat) (high : path.toNat + 18 ≤ 26186) :
    let mid := verifyForsNext s tree leaf column selected path height
    bytesAt mid 4096 18 = verifyForsStep (bytesAt s 432 18) tree.toNat leaf.toNat column.toNat
      selected.toNat (bytesAt s 4096 18) (bytesAt s path.toNat 18, height.toNat) ∧ VerifyForsFrame s mid := by
  have limit : height.toNat < 10 := UInt32.lt_iff_toNat_lt.mp more
  have inc : (height + 1).toNat = height.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
  have number := verifyFors_number column selected (height + 1) col sel
    (by rw [UInt32.le_iff_toNat_le, inc]; simp; omega)
  let parent := (column * 1024 + selected) >>> (height + 1)
  simp only [verifyForsNext, verifyForsStep, verifyFors_even selected height more, forsNode]
  split
  · have step := verifyFors_parent s tree leaf (height + 1) parent 4096 path
      (by decide) (by decide) (by omega) high
    simp only [parent, number, inc, UInt32.reduceToNat] at step
    exact step
  · have step := verifyFors_parent s tree leaf (height + 1) parent path 4096
      (by omega) high (by decide) (by decide)
    simp only [parent, number, inc, UInt32.reduceToNat] at step
    exact step

theorem verifyFors_path (s : Buf) (tree leaf column selected path height : UInt32) (nodes : List Bytes)
    (col : column < 16) (sel : selected < 1024) (count : height.toNat + nodes.length = 10)
    (low : 23018 ≤ path.toNat) (high : path.toNat + 18 * nodes.length ≤ 26186)
    (input : chunks (bytesAt s path.toNat (18 * nodes.length)) N = nodes) :
    let result := verifyForsPath s tree leaf selected (column * 1024 + selected) path height
    bytesAt result 4096 18 = (nodes.zipIdx height.toNat).foldl
      (verifyForsStep (bytesAt s 432 18) tree.toNat leaf.toNat column.toNat selected.toNat)
      (bytesAt s 4096 18) ∧ VerifyForsFrame s result := by
  induction nodes generalizing s path height with
  | nil =>
    have done : ¬ height < 10 := by rw [UInt32.lt_iff_toNat_lt]; simp at count ⊢; omega
    rw [verifyForsPath, dite_eq_right done]
    exact ⟨rfl, fun _ _ _ _ => rfl⟩
  | cons node rest prior =>
    rw [List.length_cons] at count high input
    have more : height < 10 := by rw [UInt32.lt_iff_toNat_lt]; simp; omega
    have inc : (height + 1).toNat = height.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
    have advance : (path + 18).toNat = path.toNat + 18 := by rw [UInt32.toNat_add]; simp; omega
    let mid := verifyForsNext s tree leaf column selected path height
    obtain ⟨value, frame⟩ := verifyFors_next s tree leaf column selected path height col sel more low (by omega)
    rw [show 18 * (rest.length + 1) = 18 + 18 * rest.length by omega, bytesAt_add,
      LeanKey.Spec.Correct.chunks_append (by decide) (by rw [bytesAt_length]; rfl)] at input
    obtain ⟨first, tail⟩ := List.cons.inj input
    have pub : bytesAt mid 432 18 = bytesAt s 432 18 :=
      bytesAt_congr fun pos left right => frame pos (by omega) (by omega) (by omega)
    have next : chunks (bytesAt mid (path + 18).toNat (18 * rest.length)) N = rest := by
      rw [advance, bytesAt_congr (s := s) (fun pos left _ => frame pos (by omega) (by omega) (by omega)), tail]
    obtain ⟨result, keep⟩ := prior mid (path + 18) (height + 1) (by omega) (by omega) (by omega) next
    rw [verifyForsPath, dite_eq_left more]
    change bytesAt (verifyForsPath mid _ _ _ _ _ _) _ _ = _ ∧ VerifyForsFrame s _
    constructor
    · rw [result, pub, inc, value, first, List.zipIdx_cons, List.foldl_cons]
    · intro pos min scratch dest
      exact (keep pos min scratch dest).trans (frame pos min scratch dest)

def verifyOpening (pub : Bytes) (tree leaf column selected : Nat) (opening : Bytes) :=
  let node := forsNode pub tree leaf column
  LeanKey.climb node (node 0 selected (opening.take N)) selected (chunks (opening.drop N) N)

theorem verifyFors_column (s : Buf) (tree leaf column : UInt32) (col : column < 16) :
    let result := verifyForsColumn s tree leaf column
    bytesAt result 4096 18 = verifyOpening (bytesAt s 432 18) tree.toNat leaf.toNat column.toNat
      (forsIndex s column).toNat (bytesAt s (23018 + 198 * column.toNat) 198) ∧ VerifyForsFrame s result := by
  let selected := forsIndex s column
  let opening := 23018 + 198 * column
  let number := column * 1024 + selected
  let start := verifyForsLeaf s tree leaf number opening
  have limit : column.toNat < 16 := UInt32.lt_iff_toNat_lt.mp col
  have offset : opening.toNat = 23018 + 198 * column.toNat := by
    simp only [opening, UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat]; omega
  have advance : (opening + 18).toNat = opening.toNat + 18 := by rw [UInt32.toNat_add]; simp; omega
  have sel : selected < 1024 := verifyFors_bound s column
  have bound : selected.toNat < 1024 := UInt32.lt_iff_toNat_lt.mp sel
  have packed : number.toNat = column.toNat * 1024 + selected.toNat := by
    simp only [number, UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat]; omega
  obtain ⟨value, frame⟩ := verifyFors_leaf s tree leaf number opening (by omega) (by omega)
  let nodes := chunks (bytesAt s (opening.toNat + 18) 180) N
  have size : nodes.length = 10 := by simp [nodes, chunks, N, bytesAt_length]
  have pub : bytesAt start 432 18 = bytesAt s 432 18 :=
    bytesAt_congr fun pos left right => frame pos (by omega) (by omega) (by omega)
  have input : chunks (bytesAt start (opening + 18).toNat (18 * nodes.length)) N = nodes := by
    rw [size, advance, bytesAt_congr (s := s) (fun pos left _ => frame pos (by omega) (by omega) (by omega))]
  obtain ⟨result, keep⟩ := verifyFors_path start tree leaf column selected (opening + 18) 0 nodes col sel
    (by rw [size]; rfl) (by omega) (by omega) input
  constructor
  · rw [verifyForsColumn, result, pub, value, packed, verifyOpening, ← offset,
      show 198 = 18 + 180 by rfl, bytesAt_add, N, List.take_left' (bytesAt_length ..),
      List.drop_left' (bytesAt_length ..)]
    rfl
  · intro pos min scratch dest
    exact (keep pos min scratch dest).trans (frame pos min scratch dest)

def VerifyRootsFrame (s result : Buf) (first : Nat) : Prop :=
  ∀ pos, 400 ≤ pos → (pos < 700 ∨ 776 ≤ pos) → (pos < 4096 ∨ 4114 ≤ pos) →
    (pos < 22528 + 18 * first ∨ 22816 ≤ pos) → at_ result pos = at_ s pos

def openingRoot (pub : Bytes) (tree leaf : Nat) (item : (Nat × Bytes) × Nat) :=
  verifyOpening pub tree leaf item.2 item.1.1 item.1.2

theorem verifyFors_roots (s : Buf) (tree leaf column : UInt32) (rest : Nat)
    (pub digest : Bytes) (count : column.toNat + rest = 16)
    (pubEq : bytesAt s 432 18 = pub) (data : bytesAt s 578 20 = digest) :
    let indices := (List.range' column.toNat rest).map (selection digest)
    let openings := chunks (bytesAt s (23018 + 198 * column.toNat) (198 * rest)) 198
    let result := verifyForsRoots s tree leaf column
    bytesAt result (22528 + 18 * column.toNat) (18 * rest) =
      (((indices.zip openings).zipIdx column.toNat).map (openingRoot pub tree.toNat leaf.toNat)).flatten ∧
    VerifyRootsFrame s result column.toNat := by
  induction rest generalizing s column with
  | zero =>
    have done : ¬ column < 16 := by rw [UInt32.lt_iff_toNat_lt]; simp; omega
    rw [verifyForsRoots, dite_eq_right done]
    exact ⟨by simp [bytesAt], fun _ _ _ _ _ => rfl⟩
  | succ rest prior =>
    have more : column < 16 := by rw [UInt32.lt_iff_toNat_lt]; simp; omega
    have inc : (column + 1).toNat = column.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
    let dest := 22528 + 18 * column
    let mid := verifyForsColumn s tree leaf column
    let saved := copy mid 4096 dest 18
    have offset : dest.toNat = 22528 + 18 * column.toNat := by
      simp only [dest, UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat]; omega
    obtain ⟨root, frame⟩ := verifyFors_column s tree leaf column more
    have index : (forsIndex s column).toNat = selection digest column.toNat := by
      rw [fors_index s column more, data]; rfl
    rw [pubEq, index] at root
    have storeRoot := copy_spec mid 4096 dest 18 (by decide) (by unfold arena; simp; omega)
      (.inl (by simp; omega))
    simp only [UInt32.reduceToNat, offset] at storeRoot
    have kept : VerifyRootsFrame s saved column.toNat := by
      intro pos min scratch work roots
      exact (storeRoot.frame pos (by omega)).trans (frame pos min scratch work)
    obtain ⟨roots, later⟩ := prior saved (column + 1) (by omega)
      ((bytesAt_congr fun pos left right => kept pos (by omega) (by omega) (by omega) (by omega)).trans pubEq)
      ((bytesAt_congr fun pos left right => kept pos (by omega) (by omega) (by omega) (by omega)).trans data)
    rw [inc] at roots later
    rw [verifyForsRoots, dite_eq_left more]
    constructor
    · have unchanged : bytesAt saved (23018 + 198 * (column.toNat + 1)) (198 * rest) =
          bytesAt s (23018 + 198 * (column.toNat + 1)) (198 * rest) :=
        bytesAt_congr fun pos left _ => kept pos (by omega) (by omega) (by omega) (by omega)
      rw [unchanged] at roots
      rw [show 198 * (rest + 1) = 198 + 198 * rest by omega, bytesAt_add s,
        LeanKey.Spec.Correct.chunks_append (by decide) (bytesAt_length ..),
        show 23018 + 198 * column.toNat + 198 = 23018 + 198 * (column.toNat + 1) by omega,
        show 18 * (rest + 1) = 18 + 18 * rest by omega, bytesAt_add,
        show 22528 + 18 * column.toNat + 18 = 22528 + 18 * (column.toNat + 1) by omega]
      simp only [List.range'_succ, List.map_cons, List.zip_cons_cons, List.zipIdx_cons, List.flatten_cons]
      exact congr (congrArg List.append ((bytesAt_congr fun pos left right =>
        later pos (by omega) (by omega) (by omega) (by omega)).trans (storeRoot.bytes.trans root))) roots
    · intro pos min scratch work free
      exact (later pos min scratch work (by omega)).trans (kept pos min scratch work free)

theorem verifyFors_exact (s : Buf) (tree leaf : UInt32) :
    let result := verifyForsF s tree leaf
    bytesAt result 610 18 = LeanKey.forsPkFromSig (bytesAt s 432 18) tree.toNat leaf.toNat
      ((List.range 16).map (selection (bytesAt s 578 20))) (bytesAt s 23018 3168) ∧
    ∀ pos, 400 ≤ pos → (pos < 610 ∨ 628 ≤ pos) → (pos < 700 ∨ 1028 ≤ pos) →
      (pos < 4096 ∨ 4114 ≤ pos) → (pos < 22528 ∨ 22816 ≤ pos) → at_ result pos = at_ s pos := by
  let mid := verifyForsRoots s tree leaf 0
  obtain ⟨roots, frame⟩ := verifyFors_roots s tree leaf 0 16 _ _ rfl rfl rfl
  have pub : bytesAt mid 432 18 = bytesAt s 432 18 :=
    bytesAt_congr fun pos left right => frame pos (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hash, keep⟩ := compress_roots mid tree leaf
  constructor
  · change bytesAt mid 22528 288 = _ at roots
    change bytesAt (compressRoots mid tree leaf) 610 18 = _
    rw [hash, pub, roots, List.range_eq_range']
    rfl
  · intro pos min dest scratch work free
    exact (keep pos min dest scratch).trans (frame pos min (by omega) work free)

end Spec.Fast
