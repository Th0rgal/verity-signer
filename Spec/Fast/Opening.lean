import Spec.Fast.Fors
import Spec.Fast.Index
import Spec.Fast.Secrets
import Spec.Fast.Root
import Spec.Correct.Fors

namespace Spec.Fast

open LeanKey.Fast LeanKey.Keccak
open LeanKey (Bytes chunks N A FORS_TREE)
open LeanKey.Spec.Correct (forsSk forsOpening forsRoot forsLeaves_length forsLeaves_uniform)

theorem chunk_row (s : Buf) (base count : Nat) :
    Row s base count (chunks (bytesAt s base (18 * count)) N) := by
  induction count generalizing base with
  | zero => intro index small; omega
  | succ count prior =>
    rw [show 18 * (count + 1) = 18 + 18 * count by omega, bytesAt_add,
      LeanKey.Spec.Correct.chunks_append (by decide) (by rw [bytesAt_length]; rfl)]
    intro index small
    cases index with
    | zero => simp
    | succ index =>
      rw [List.getD_cons_succ, show base + 18 * (index + 1) = base + 18 + 18 * index by omega]
      exact prior _ index (by omega)

def columnKeys (s : Buf) (tree leaf column : UInt32) :=
  shakeAt (copy (address s 0 tree 6 leaf 0 (column * 1024)) 400 740 32) 700 72 4096 18432

theorem column_keys (s : Buf) (tree leaf column : UInt32) (bounded : column < 16) :
    Row (columnKeys s tree leaf column) 4096 1024
      (forsSk (bytesAt s 432 18) (bytesAt s 400 32) tree.toNat leaf.toNat column.toNat) ∧
    ∀ pos, 400 ≤ pos → (pos < 700 ∨ 772 ≤ pos) → (pos < 4096 ∨ 22528 ≤ pos) →
      at_ (columnKeys s tree leaf column) pos = at_ s pos := by
  constructor
  · unfold forsSk
    rw [← fors_secrets s tree leaf column bounded]
    exact chunk_row _ _ _
  intro pos low scratch work
  let tagged := address s 0 tree 6 leaf 0 (column * 1024)
  have tag := address_writes s 0 tree 6 leaf 0 (column * 1024)
  have copied := copy_spec tagged 400 740 32 (by decide) (by decide) (by decide)
  simp only [UInt32.reduceToNat] at copied
  have src : Window 700 72 := by unfold Window; decide
  have dst : Window 4096 18432 := by unfold Window; decide
  exact (hashWork_frame (copy tagged 400 740 32) 31 src dst pos low work).trans
    ((copied.frame pos (by omega)).trans (tag.frame pos (by omega)))

def openColumn (s : Buf) (tree leaf column selected dest : UInt32) :=
  let saved := copy (columnKeys s tree leaf column) (4096 + 18 * selected) dest 18
  let tagged := address saved 0 tree 3 leaf 0 (column * 1024)
  forsPath (forsLevel tagged (column * 1024) 1024 18 0) column selected dest 0

theorem open_column (s : Buf) (tree leaf column selected dest : UInt32)
    (bounded : column < 16) (valid : selected.toNat < 1024)
    (offset : dest.toNat = 23018 + 198 * column.toNat) :
    let result := openColumn s tree leaf column selected dest
    let pub := bytesAt s 432 18
    let seed := bytesAt s 400 32
    let pair := (selected.toNat, column.toNat)
    bytesAt result dest.toNat 198 = forsOpening pub seed tree.toNat leaf.toNat pair ∧
    bytesAt result (22528 + 18 * column.toNat) 18 = forsRoot pub seed tree.toNat leaf.toNat pair ∧
    ∀ pos, 400 ≤ pos → (pos < 700 ∨ 776 ≤ pos) → (pos < 4096 ∨ 22528 ≤ pos) →
      (pos < 22528 + 18 * column.toNat ∨ 22528 + 18 * column.toNat + 18 ≤ pos) →
      (pos < dest.toNat ∨ dest.toNat + 198 ≤ pos) → at_ result pos = at_ s pos := by
  have small : column.toNat < 16 := UInt32.lt_iff_toNat_lt.mp bounded
  let pub := bytesAt s 432 18
  let seed := bytesAt s 400 32
  let keys := forsSk pub seed tree.toNat leaf.toNat column.toNat
  let raw := columnKeys s tree leaf column
  let src := 4096 + 18 * selected
  let saved := copy raw src dest 18
  let tagged := address saved 0 tree 3 leaf 0 (column * 1024)
  let bottom := forsLeaves pub tree.toNat leaf.toNat column.toNat keys
  let hashed := forsLevel tagged (column * 1024) 1024 18 0
  obtain ⟨row, keep⟩ := column_keys s tree leaf column bounded
  have fromKey : src.toNat = 4096 + 18 * selected.toNat := by
    simp only [src, UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat]; omega
  have copied := copy_spec raw src dest 18 (by unfold arena; simp; omega)
    (by unfold arena; simp; omega) (.inl (by simp; omega))
  simp only [UInt32.reduceToNat, fromKey] at copied
  have tag := address_writes saved 0 tree 3 leaf 0 (column * 1024)
  have stable : bytesAt saved 432 18 = pub := by
    apply bytesAt_congr
    intro pos left right
    exact (copied.frame pos (by omega)).trans (keep pos (by omega) (by omega) (by omega))
  have header : bytesAt tagged 700 36 = pub ++ adrsPre 0 tree.toNat FORS_TREE leaf.toNat 0 := by
    have data := tag.bytes
    rw [stable, show 40 = 36 + 4 by rfl, bytesAt_add, adrs_eq, ← List.append_assoc] at data
    exact (List.append_inj data (by simp only [pub, bytesAt_length, List.length_append, adrsPre_length])).1
  have ready : Row tagged 4096 1024 keys := by
    intro index bound
    apply Eq.trans _ (row index bound)
    apply bytesAt_congr
    intro pos left right
    exact (tag.frame pos (by omega)).trans (copied.frame pos (by omega))
  have count : keys.length = 1024 := (LeanKey.Spec.secrets_uniform _ _ _ _).2
  obtain ⟨leaves, frame⟩ := fors_leaves tagged column pub tree.toNat leaf.toNat keys small count header ready
  have start : bytesAt hashed 700 36 = pub ++ adrsPre 0 tree.toNat FORS_TREE leaf.toNat 0 :=
    (bytesAt_congr fun pos left right => frame pos (by omega) (by omega) (by omega)).trans header
  obtain ⟨path, root, later⟩ := fors_path hashed column selected dest 0 10 pub tree.toNat leaf.toNat
    bottom small valid offset rfl (forsLeaves_length pub seed tree.toNat leaf.toNat column.toNat)
    (forsLeaves_uniform pub seed tree.toNat leaf.toNat column.toNat) start (by
      rw [LeanKey.Spec.Correct.merkle_getD _ _ _ _ (by decide)]; exact leaves)
  refine ⟨?_, root, ?_⟩
  · have retained : bytesAt (openColumn s tree leaf column selected dest) dest.toNat 18 =
        bytesAt saved dest.toNat 18 := by
      apply bytesAt_congr
      intro pos left right
      exact (later pos (by omega) (by omega) (by omega) (by omega) (.inl (by simp; omega))).trans
        ((frame pos (by omega) (by omega) (by omega)).trans (tag.frame pos (by omega)))
    rw [show 198 = 18 + 180 by rfl, bytesAt_add, retained, copied.bytes, row _ valid,
      forsOpening, LeanKey.Spec.Correct.path, List.range_eq_range']
    exact congrArg (List.append _) path
  · intro pos low scratch work outside free
    exact (later pos low (by omega) work outside (by simp; omega)).trans
      ((frame pos low (by omega) work).trans ((tag.frame pos (by omega)).trans
        ((copied.frame pos (by omega)).trans (keep pos low (by omega) work))))

def selection (digest : Bytes) (column : Nat) :=
  LeanKey.toNat digest / 2 ^ (160 - A * (column + 1)) % 2 ^ A

def ColumnsFrame (s result : Buf) (first : Nat) : Prop :=
  ∀ pos, 400 ≤ pos → (pos < 700 ∨ 776 ≤ pos) → (pos < 4096 ∨ 22528 ≤ pos) →
    (pos < 22528 + 18 * first ∨ 22816 ≤ pos) →
    (pos < 23018 + 198 * first ∨ 26186 ≤ pos) → at_ result pos = at_ s pos

theorem fors_columns (s : Buf) (tree leaf column : UInt32) (rest : Nat)
    (pub seed digest : Bytes) (count : column.toNat + rest = 16)
    (pubEq : bytesAt s 432 18 = pub) (secret : bytesAt s 400 32 = seed)
    (data : bytesAt s 578 20 = digest) :
    let pairs := ((List.range' column.toNat rest).map (selection digest)).zipIdx column.toNat
    let result := forsTrees s tree leaf column
    bytesAt result (22528 + 18 * column.toNat) (18 * rest) =
      (pairs.map (forsRoot pub seed tree.toNat leaf.toNat)).flatten ∧
    bytesAt result (23018 + 198 * column.toNat) (198 * rest) =
      (pairs.map (forsOpening pub seed tree.toNat leaf.toNat)).flatten ∧
    ColumnsFrame s result column.toNat := by
  induction rest generalizing s column with
  | zero =>
    have done : ¬ column < 16 := by rw [UInt32.lt_iff_toNat_lt]; simp; omega
    rw [forsTrees, dite_eq_right done]
    exact ⟨by simp [bytesAt], by simp [bytesAt], fun _ _ _ _ _ _ => rfl⟩
  | succ rest prior =>
    have more : column < 16 := by rw [UInt32.lt_iff_toNat_lt]; simp; omega
    have inc : (column + 1).toNat = column.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
    let dest := 23018 + 198 * column
    let mid := openColumn s tree leaf column (forsIndex s column) dest
    have offset : dest.toNat = 23018 + 198 * column.toNat := by
      simp only [dest, UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat]; omega
    have index : (forsIndex s column).toNat = selection digest column.toNat := by
      rw [fors_index s column more, data]; rfl
    have valid : (forsIndex s column).toNat < 1024 := by
      rw [index]; exact Nat.mod_lt _ (by decide : 0 < 2 ^ A)
    obtain ⟨opening, root, frame⟩ := open_column s tree leaf column _ dest more valid offset
    rw [pubEq, secret, index, offset] at opening
    rw [pubEq, secret, index] at root
    obtain ⟨roots, openings, later⟩ := prior mid (column + 1) (by omega)
      ((bytesAt_congr fun pos left right => frame pos (by omega) (by omega) (by omega) (by omega) (by omega)).trans pubEq)
      ((bytesAt_congr fun pos left right => frame pos left (by omega) (by omega) (by omega) (by omega)).trans secret)
      ((bytesAt_congr fun pos left right => frame pos (by omega) (by omega) (by omega) (by omega) (by omega)).trans data)
    rw [inc] at roots openings later
    rw [forsTrees, dite_eq_left more]
    simp only [List.range'_succ, List.map_cons, List.zipIdx_cons, List.flatten_cons]
    refine ⟨?_, ?_, ?_⟩
    · rw [show 18 * (rest + 1) = 18 + 18 * rest by omega, bytesAt_add,
        show 22528 + 18 * column.toNat + 18 = 22528 + 18 * (column.toNat + 1) by omega]
      exact congr (congrArg List.append ((bytesAt_congr fun pos left right =>
        later pos (by omega) (by omega) (by omega) (by omega) (by omega)).trans root)) roots
    · rw [show 198 * (rest + 1) = 198 + 198 * rest by omega, bytesAt_add,
        show 23018 + 198 * column.toNat + 198 = 23018 + 198 * (column.toNat + 1) by omega]
      exact congr (congrArg List.append ((bytesAt_congr fun pos left right =>
        later pos (by omega) (by omega) (by omega) (by omega) (by omega)).trans opening)) openings
    · intro pos low scratch work rootsFree sigFree
      exact (later pos low scratch (by omega) (by omega) (by omega)).trans
        (frame pos low scratch (by omega) (by omega) (by omega))

def compressRoots (mid : Buf) (tree leaf : UInt32) :=
  hashAt (copy (address mid 0 tree 4 leaf 0 0) 22528 740 288) 700 328 610

theorem compress_roots (mid : Buf) (tree leaf : UInt32) :
    bytesAt (compressRoots mid tree leaf) 610 18 = LeanKey.th (bytesAt mid 432 18)
      (LeanKey.adrs 0 tree.toNat LeanKey.FORS_ROOTS leaf.toNat) (bytesAt mid 22528 288) ∧
    ∀ pos, 400 ≤ pos → (pos < 610 ∨ 628 ≤ pos) → (pos < 700 ∨ 1028 ≤ pos) →
      at_ (compressRoots mid tree leaf) pos = at_ mid pos := by
  let tagged := address mid 0 tree 4 leaf 0 0
  let staged := copy tagged 22528 740 288
  have tag := address_writes mid 0 tree 4 leaf 0 0
  have copied := copy_spec tagged 22528 740 288 (by decide) (by decide) (by decide)
  simp only [UInt32.reduceToNat] at copied tag
  have full := tag.append copied rfl
  have input : Window 700 328 := by unfold Window; decide
  have output : Window 610 18 := by unfold Window; decide
  have hash := hashWork_keccak staged input output (by decide)
  simp only [UInt32.reduceToNat] at hash
  constructor
  · rw [compressRoots, hashAt, hash, show 328 = 40 + 288 by rfl, full.bytes,
      tag.out.bytesAt (by decide) (.inr (by decide))]
    rfl
  · intro pos low dest scratch
    exact (hashWork_frame staged 1 input output pos low dest).trans (full.frame pos scratch)

theorem fors_sign_spec (s : Buf) (tree leaf : UInt32) :
    let result := forsSignF s tree leaf
    let indices := (List.range LeanKey.K).map (selection (bytesAt s 578 20))
    (bytesAt result 610 18, bytesAt result 23018 3168) =
      LeanKey.forsSign (bytesAt s 432 18) (bytesAt s 400 32) tree.toNat leaf.toNat indices ∧
    ∀ pos, 400 ≤ pos → (pos < 610 ∨ 628 ≤ pos) → (pos < 700 ∨ 1028 ≤ pos) →
      (pos < 4096 ∨ 22816 ≤ pos) → (pos < 23018 ∨ 26186 ≤ pos) → at_ result pos = at_ s pos := by
  let mid := forsTrees s tree leaf 0
  obtain ⟨roots, openings, frame⟩ := fors_columns s tree leaf 0 16 (bytesAt s 432 18)
    (bytesAt s 400 32) (bytesAt s 578 20) rfl rfl rfl rfl
  simp only [UInt32.reduceToNat, Nat.mul_zero, Nat.add_zero] at roots openings frame
  have pub : bytesAt mid 432 18 = bytesAt s 432 18 :=
    bytesAt_congr fun pos left right => frame pos (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hash, keep⟩ := compress_roots mid tree leaf
  constructor
  · have sig : bytesAt (forsSignF s tree leaf) 23018 3168 = bytesAt mid 23018 3168 :=
      bytesAt_congr fun pos left _ => keep pos (by omega) (by omega) (by omega)
    change bytesAt mid 22528 288 = _ at roots
    change bytesAt mid 23018 3168 = _ at openings
    rw [pub, roots] at hash
    rw [show forsSignF s tree leaf = compressRoots mid tree leaf by rfl] at sig ⊢
    rw [sig, openings, hash, LeanKey.Spec.Correct.forsSign_eq', LeanKey.Spec.Correct.forsStep_foldl,
      List.range_eq_range', List.nil_append, List.nil_append]
    <;> rfl
  · intro pos low dest scratch work free
    exact (keep pos low dest scratch).trans (frame pos low (by omega) (by omega) (by omega) free)

theorem selected_fors (s : Buf) (sk : LeanKey.SecretKey) (layout : KeyLayout s sk)
    (random : Bytes) (index : Nat) (indices : List Nat)
    (found : selected (randomizerF s) = some (random, index, indices)) :
    let mid := randomizerF s
    let result := forsSignF mid (indexF mid >>> 5) (indexF mid &&& 31)
    let ref := LeanKey.forsSign sk.P sk.S (LeanKey.position index 0).1 (LeanKey.position index 0).2 indices
    bytesAt result 23000 3186 = random ++ ref.2 ∧ bytesAt result 610 18 = ref.1 ∧
      at_ result 646 = 0 ∧ KeyLayout result sk := by
  let mid := randomizerF s
  let result := forsSignF mid (indexF mid >>> 5) (indexF mid &&& 31)
  change selected mid = _ at found
  rw [selected] at found
  split at found
  · rename_i clear
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj found) |>.imp_right Prod.mk.inj
    have picks : ((List.range 16).map fun column => (forsIndex mid column.toUInt32).toNat) =
        (List.range LeanKey.K).map (selection (bytesAt mid 578 20)) := by
      apply List.map_congr_left
      intro column member
      have small := List.mem_range.mp member
      have limit : column.toUInt32 < 16 := by rw [UInt32.lt_iff_toNat_lt]; simp; omega
      rw [fors_index _ _ limit, show column.toUInt32.toNat = column by simp; omega]; rfl
    obtain ⟨signed, frame⟩ := fors_sign_spec mid (indexF mid >>> 5) (indexF mid &&& 31)
    have fields (off len : Nat) (low : 400 ≤ off) (high : off + len ≤ 536) :
        bytesAt mid off len = bytesAt s off len :=
      bytesAt_congr fun pos left right => randomizer_frame s pos (by omega) (by omega) (by omega) (by omega) (by omega)
    have tree : (indexF mid >>> 5).toNat = (LeanKey.position (indexF mid).toNat 0).1 := by
      rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, LeanKey.position, List.take_zero,
        List.sum_nil, Nat.pow_zero, Nat.div_one]; rfl
    have leaf : (indexF mid &&& 31).toNat = (LeanKey.position (indexF mid).toNat 0).2 := by
      rw [low_bits _ 5 31 rfl, LeanKey.position, List.take_zero, List.sum_nil, Nat.pow_zero, Nat.div_one]; rfl
    rw [fields 432 18 (by decide) (by decide), fields 400 32 (by decide) (by decide), layout.pub,
      layout.seed, tree, leaf, ← picks] at signed
    have kept (pos : Nat) (low : 400 ≤ pos) (outside : pos < 536 ∨ 3900 ≤ pos)
        (apart : pos < 4096 ∨ 26186 ≤ pos) : at_ result pos = at_ s pos :=
      (frame pos low (by omega) (by omega) (by omega) (by omega)).trans
        (randomizer_frame s pos low (by omega) (by omega) (by omega) (by omega))
    have saved (off len : Nat) (low : 400 ≤ off) (high : off + len ≤ 536) :
        bytesAt result off len = bytesAt s off len :=
      bytesAt_congr fun pos left right => kept pos (by omega) (by omega) (by omega)
    refine ⟨?_, congrArg Prod.fst signed, (frame 646 (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans clear, ⟨(saved 400 32 (by decide) (by decide)).trans layout.seed,
      (saved 432 18 (by decide) (by decide)).trans layout.pub, (saved 450 32 (by decide) (by decide)).trans layout.prf,
      (saved 482 18 (by decide) (by decide)).trans layout.root, ?_,
      layout.kept.transfer (fun pos left _ => kept pos (by omega) (by omega) (by omega))⟩⟩
    · have prefixEq : bytesAt result 23000 18 = bytesAt mid 23000 18 :=
        bytesAt_congr fun pos left right => frame pos (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [show 3186 = 18 + 3168 by rfl, bytesAt_add, prefixEq, show 23000 + 18 = 23018 by rfl]
      apply congrArg (fun tail => bytesAt mid 23000 18 ++ tail)
      have tailEq := congrArg Prod.snd signed
      dsimp only at tailEq
      exact tailEq
    · exact (bytesAt_congr fun pos left right => kept pos (by omega) (by omega) (by omega)).trans layout.nodes
  · contradiction

end Spec.Fast
