/-
  Spec.Signer: what the signer computes, as byte lengths and ranges.

  `sign` returns `some sig` only with `sig.length = SIG`, and only after a randomizer whose index
  lands in the kept leaves of a well-formed key. The proofs use `Spec.Bytes` and the definitions of
  the port.
-/

import Spec.Bytes

namespace LeanKey.Spec

open LeanKey

/-! ### Paths, FORS, layers, signatures -/

theorem wotsPk_length (P S : Bytes) (layer tree leaf : Nat) : (wotsPk P S layer tree leaf).length = N :=
  th_length _ _ _

theorem path_length (node : Nat → Nat → Bytes → Bytes) (hnode : ∀ z i x, (node z i x).length = N)
    (h : Nat) (leaves : List Bytes) (hl : Uniform N leaves) (hlen : leaves.length = 2 ^ h)
    (leaf : Nat) (hleaf : leaf < 2 ^ h) :
    ((List.range h).map fun z =>
      ((merkle node h leaves).getD z []).getD ((leaf / 2 ^ z).xor 1) []).flatten.length = h * N := by
  have hu : Uniform N ((List.range h).map fun z =>
      ((merkle node h leaves).getD z []).getD ((leaf / 2 ^ z).xor 1) []) := by
    refine uniform_map_on _ _ fun z hz => ?_
    have hz' : z < h := List.mem_range.mp hz
    have hL := merkle_level node hnode h leaves hl z (by omega)
    have hsz : ((merkle node h leaves).getD z []).length = 2 ^ (h - z) := by
      rw [hL.1, hlen]
      have hpow : 2 ^ h = 2 ^ z * 2 ^ (h - z) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      rw [hpow, Nat.mul_div_right _ (Nat.pow_pos (by decide))]
    have hidx : (leaf / 2 ^ z).xor 1 < ((merkle node h leaves).getD z []).length := by
      rw [hsz]
      have hdiv : leaf / 2 ^ z < 2 ^ (h - z) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (show (0 : Nat) < 2 by decide)),
          ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
        exact hleaf
      have hone : 1 < 2 ^ (h - z) := by
        have : 2 ^ 1 ≤ 2 ^ (h - z) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact Nat.xor_lt_two_pow hdiv hone
    exact getD_length hL.2 hidx
  rw [flatten_uniform hu, List.length_map, List.length_range]

/-- The step of `forsSign`, mirrored: `forsSign_eq` checks that it is the implementation's. -/
private def forsStep (P S : Bytes) (tree leaf : Nat) (acc : Bytes × Bytes) (sc : Nat × Nat) :
    Bytes × Bytes :=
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

theorem forsSign_eq (P S : Bytes) (tree leaf : Nat) (indices : List Nat) :
    (forsSign P S tree leaf indices).2 =
      (indices.zipIdx.foldl (forsStep P S tree leaf) ([], [])).2 := rfl

theorem forsStep_snd (P S : Bytes) (tree leaf : Nat) (acc : Bytes × Bytes) (sc : Nat × Nat) :
    (forsStep P S tree leaf acc sc).2 =
      acc.2 ++ (secrets P S (2 ^ A) (adrs 0 tree FORS_PRF leaf 0 (sc.2 * 2 ^ A))).getD sc.1 [] ++
        ((List.range A).map fun z =>
          ((merkle (forsNode P tree leaf sc.2) A
            ((secrets P S (2 ^ A) (adrs 0 tree FORS_PRF leaf 0 (sc.2 * 2 ^ A))).zipIdx.map
              fun (x, j) => forsNode P tree leaf sc.2 0 j x)).getD z []).getD
            ((sc.1 / 2 ^ z).xor 1) []).flatten := rfl

theorem forsStep_length (P S : Bytes) (tree leaf : Nat) (acc : Bytes × Bytes) (sc : Nat × Nat)
    (n : Nat) (hacc : acc.2.length = n * ((1 + A) * N)) (hs : sc.1 < 2 ^ A) :
    (forsStep P S tree leaf acc sc).2.length = (n + 1) * ((1 + A) * N) := by
  rw [forsStep_snd]
  have hsk := secrets_uniform P S (2 ^ A) (adrs 0 tree FORS_PRF leaf 0 (sc.2 * 2 ^ A))
  have hleaves : Uniform N ((secrets P S (2 ^ A) (adrs 0 tree FORS_PRF leaf 0 (sc.2 * 2 ^ A))).zipIdx.map
      fun (x, j) => forsNode P tree leaf sc.2 0 j x) :=
    uniform_map_on _ _ fun _ _ => th_length _ _ _
  have hpath : ((List.range A).map fun z =>
      ((merkle (forsNode P tree leaf sc.2) A
        ((secrets P S (2 ^ A) (adrs 0 tree FORS_PRF leaf 0 (sc.2 * 2 ^ A))).zipIdx.map
          fun (x, j) => forsNode P tree leaf sc.2 0 j x)).getD z []).getD
        ((sc.1 / 2 ^ z).xor 1) []).flatten.length = A * N :=
    path_length (forsNode P tree leaf sc.2) (fun _ _ _ => th_length _ _ _) A _
      hleaves (by simp [hsk.2]) sc.1 hs
  have hget : ((secrets P S (2 ^ A) (adrs 0 tree FORS_PRF leaf 0 (sc.2 * 2 ^ A))).getD sc.1 []).length = N :=
    getD_length hsk.1 (by rw [hsk.2]; exact hs)
  simp only [List.length_append, hget, hpath, hacc]
  have hstep : (n + 1) * ((1 + A) * N) = n * ((1 + A) * N) + N + A * N := by
    rw [Nat.succ_mul, Nat.add_mul 1 A N, Nat.one_mul]
    omega
  rw [hstep]

theorem fors_foldl_length (P S : Bytes) (tree leaf : Nat) :
    ∀ (l : List (Nat × Nat)) (acc : Bytes × Bytes) (n : Nat), acc.2.length = n * ((1 + A) * N) →
      (∀ p ∈ l, p.1 < 2 ^ A) →
      (l.foldl (forsStep P S tree leaf) acc).2.length = (n + l.length) * ((1 + A) * N)
  | [], acc, n, hacc, _ => by simp [hacc]
  | p :: l, acc, n, hacc, hb => by
      simp only [List.foldl_cons]
      have h1 := forsStep_length P S tree leaf acc p n hacc (hb p (by simp))
      have hr := fors_foldl_length P S tree leaf l (forsStep P S tree leaf acc p) (n + 1) h1
        (fun q hq => hb q (by simp [hq]))
      rw [hr]
      congr 1
      simp only [List.length_cons]
      omega

theorem forsSign_sig_length (P S : Bytes) (tree leaf : Nat) (indices : List Nat)
    (hb : ∀ s ∈ indices, s < 2 ^ A) :
    (forsSign P S tree leaf indices).2.length = indices.length * ((1 + A) * N) := by
  rw [forsSign_eq]
  have h := fors_foldl_length P S tree leaf (indices.zipIdx 0) ([], []) 0 (by simp)
    (fun p hp => hb p.1 (mem_zipIdx_fst hp))
  simpa using h

theorem signLayer_lower_length {sk : SecretKey} {index layer : Nat} {M sig root : Bytes}
    (hl : layer < 2) (h : signLayer sk index layer M = some (sig, root)) :
    sig.length = 4 + V * N + LAYERS.getD layer 0 * N := by
  unfold signLayer at h
  rcases hp : position index layer with ⟨tree, leaf⟩
  rw [hp] at h
  dsimp only at h
  cases hw : wotsSign sk.P sk.S layer tree leaf M with
  | none => simp [hw] at h
  | some wots =>
      simp only [hw, hl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      have hwots : wots.length = 4 + V * N := wotsSign_length hw
      generalize hheight : LAYERS.getD layer 0 = height
      have hleaf : leaf < 2 ^ height := by
        have h2 := congrArg Prod.snd hp
        unfold position at h2
        dsimp only at h2
        rw [hheight] at h2
        rw [← h2]
        exact Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hpath : ((List.range height).map fun z =>
          ((merkle (treeNode sk.P layer tree) height
            ((List.range (2 ^ height)).map (wotsPk sk.P sk.S layer tree))).getD z []).getD
            ((leaf / 2 ^ z).xor 1) []).flatten.length = height * N :=
        path_length (treeNode sk.P layer tree) (fun _ _ _ => th_length _ _ _) height
          ((List.range (2 ^ height)).map (wotsPk sk.P sk.S layer tree))
          (uniform_map_on _ _ fun j _ => wotsPk_length _ _ _ _ j)
          (by simp) leaf hleaf
      simp only [List.length_append, hwots, hpath]

/-- A secret key is well formed when its kept tree and its surrogates are those of `keygen`. -/
structure KeyWellFormed (sk : SecretKey) : Prop where
  kept : sk.kept = merkle (treeNode sk.P 2 0) sk.b
    ((List.range (2 ^ sk.b)).map (wotsPk sk.P sk.S 2 0))
  surrogates : sk.surrogates =
    if sk.b < 18 then secrets sk.P sk.S (18 - sk.b) (adrs 2 0 SURROGATE) else []

theorem keygen_wellFormed (S : Bytes) (b : Nat) : KeyWellFormed (keygen S b).2 := ⟨rfl, rfl⟩

theorem signLayer_top_length {sk : SecretKey} (hw : KeyWellFormed sk) (hb : sk.b ≤ 18)
    {index : Nat} {M sig root : Bytes} (hleaf : (position index 2).2 < 2 ^ sk.b)
    (h : signLayer sk index 2 M = some (sig, root)) :
    sig.length = 4 + V * N + 18 * N := by
  unfold signLayer at h
  rcases hp : position index 2 with ⟨tree, leaf⟩
  rw [hp] at h
  dsimp only at h
  cases hwots : wotsSign sk.P sk.S 2 tree leaf M with
  | none => simp [hwots] at h
  | some wots =>
      simp only [hwots, show ¬ (2 < 2) by decide, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      have hwots' : wots.length = 4 + V * N := wotsSign_length hwots
      have hleaf' : leaf < 2 ^ sk.b := by
        have h2 := congrArg Prod.snd hp
        dsimp only at h2
        rw [h2] at hleaf
        exact hleaf
      have hpath : ((List.range sk.b).map fun z =>
          (sk.kept.getD z []).getD ((leaf / 2 ^ z).xor 1) []).flatten.length = sk.b * N := by
        rw [hw.kept]
        exact path_length (treeNode sk.P 2 0) (fun _ _ _ => th_length _ _ _) sk.b
          ((List.range (2 ^ sk.b)).map (wotsPk sk.P sk.S 2 0))
          (uniform_map_on _ _ fun j _ => wotsPk_length _ _ _ _ j)
          (by simp) leaf hleaf'
      have hsur : sk.surrogates.flatten.length = (18 - sk.b) * N := by
        rw [hw.surrogates]
        split
        · next hlt =>
            have hs := secrets_uniform sk.P sk.S (18 - sk.b) (adrs 2 0 SURROGATE)
            rw [flatten_uniform hs.1, hs.2]
        · next hge =>
            have h0 : 18 - sk.b = 0 := by omega
            simp [h0]
      simp only [List.length_append, hwots', hpath, hsur]
      rw [show N = 18 from rfl]
      omega

theorem digest_indices (R P root m : Bytes) :
    (digest R P root m).2.length = K ∧ ∀ s ∈ (digest R P root m).2, s < 2 ^ A := by
  unfold digest
  refine ⟨by simp, ?_⟩
  intro s hs
  rcases List.mem_map.mp hs with ⟨c, _, rfl⟩
  exact Nat.mod_lt _ (by decide)

theorem randomizer_ok {sk : SecretKey} {m : Bytes} :
    ∀ (attempts r : Nat) {R : Bytes} {index : Nat} {indices : List Nat},
      randomizer sk m attempts r = some (R, index, indices) →
      R.length = N ∧ (position index 2).2 < 2 ^ sk.b ∧ indices.length = K ∧
        ∀ s ∈ indices, s < 2 ^ A
  | 0, _, _, _, _, h => by simp [randomizer] at h
  | attempts + 1, r, R, index, indices, h => by
      unfold randomizer at h
      rcases hD : digest (be N r) sk.P sk.root m with ⟨i, is⟩
      rw [hD] at h
      by_cases hc : (position i 2).2 < 2 ^ sk.b
      · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        obtain ⟨hK, hA⟩ := digest_indices (be N r) sk.P sk.root m
        rw [hD] at hK hA
        exact ⟨be_length N r, hc, hK, hA⟩
      · simp only [hc, ↓reduceIte] at h
        exact randomizer_ok attempts ((r + 1) % 2 ^ (8 * N)) h

theorem sign_length {sk : SecretKey} {m sig : Bytes} (hw : KeyWellFormed sk) (hb : sk.b ≤ 18)
    (h : sign sk m = some sig) : sig.length = SIG := by
  unfold sign at h
  by_cases hm : m.length ≠ MSG_LEN
  · simp [hm] at h
  · simp only [hm, ↓reduceIte] at h
    generalize hrr : toNat ((keccak256 (sk.prf ++ sk.P ++ FRAME ++ m)).take N) = r at h
    cases hr : randomizer sk m ATTEMPTS r with
    | none => simp [hr] at h
    | some p =>
      rcases p with ⟨R, index, indices⟩
      obtain ⟨hR, hkept, hK, hA⟩ := randomizer_ok _ _ hr
      rw [hr] at h
      dsimp only at h
      rcases hp : position index 0 with ⟨tree, leaf⟩
      rw [hp] at h
      dsimp only at h
      rcases hF : forsSign sk.P sk.S tree leaf indices with ⟨M, fors⟩
      rw [hF] at h
      dsimp only at h
      cases h0 : signLayer sk index 0 M with
      | none => simp [h0] at h
      | some p0 =>
        rcases p0 with ⟨sig0, M0⟩
        rw [h0] at h
        dsimp only at h
        cases h1 : signLayer sk index 1 M0 with
        | none => simp [h1] at h
        | some p1 =>
          rcases p1 with ⟨sig1, M1⟩
          rw [h1] at h
          dsimp only at h
          cases h2 : signLayer sk index 2 M1 with
          | none => simp [h2] at h
          | some p2 =>
            rcases p2 with ⟨sig2, M2⟩
            rw [h2] at h
            dsimp only at h
            simp only [Option.some.injEq] at h
            subst h
            have hfors : fors.length = K * (A + 1) * N := by
              have hf := forsSign_sig_length sk.P sk.S tree leaf indices hA
              rw [hF, hK] at hf
              dsimp only at hf
              rw [Nat.mul_assoc, Nat.add_comm A 1]
              exact hf
            have hl0 : LAYERS.getD 0 0 = 5 := rfl
            have hl1 : LAYERS.getD 1 0 = 5 := rfl
            have hs0 : sig0.length = 4 + V * N + 5 * N := by
              have := signLayer_lower_length (by decide : 0 < 2) h0
              rw [hl0] at this
              exact this
            have hs1 : sig1.length = 4 + V * N + 5 * N := by
              have := signLayer_lower_length (by decide : 1 < 2) h1
              rw [hl1] at this
              exact this
            have hs2 : sig2.length = 4 + V * N + 18 * N :=
              signLayer_top_length hw hb hkept h2
            simp only [List.length_append, hR, hfors, hs0, hs1, hs2]
            decide

/-! ### Key generation: the lengths of the root, the public key and the PRF secret -/

theorem foldl_length {α : Type} (l : List α) (f : Bytes → α → Bytes) (init : Bytes) (c : Nat)
    (hinit : init.length = c) (hf : ∀ v a, v.length = c → (f v a).length = c) :
    (l.foldl f init).length = c := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a l ih => exact ih (f init a) (hf init a hinit)

theorem merkle_root_length (node : Nat → Nat → Bytes → Bytes)
    (hnode : ∀ z i x, (node z i x).length = N) (h : Nat) (leaves : List Bytes)
    (hl : Uniform N leaves) (hlen : leaves.length = 2 ^ h) :
    (((merkle node h leaves).getD h []).getD 0 []).length = N := by
  have hL := merkle_level node hnode h leaves hl h (Nat.le_refl _)
  refine getD_length hL.2 ?_
  rw [hL.1, hlen, Nat.div_self (Nat.pow_pos (by decide))]
  exact Nat.zero_lt_one

theorem keygen_root_length (S : Bytes) (b : Nat) : ((keygen S b).2).root.length = N := by
  simp only [keygen]
  apply foldl_length _ _ _ N
  · exact merkle_root_length (treeNode _ 2 0) (fun _ _ _ => th_length _ _ _) b _
      (uniform_map_on _ _ fun j _ => wotsPk_length _ _ _ _ j) (by simp)
  · intro v a _
    exact th_length _ _ _

/-- The public key of a seed is `2 N` bytes: the public parameter and the root. -/
theorem publicKey_length (S : Bytes) (b : Nat) : (keygen S b).1.length = 2 * N := by
  have hP : ((keygen S b).2).P.length = N := by
    simp [keygen, List.length_take, shake256_length, N]
  have hpk : (keygen S b).1 = ((keygen S b).2).P ++ ((keygen S b).2).root := rfl
  rw [hpk, List.length_append, hP, keygen_root_length]
  omega

/-- The PRF secret of a key is 32 bytes. -/
theorem keygen_prf_length (S : Bytes) (b : Nat) : ((keygen S b).2).prf.length = 32 := by
  simp [keygen, List.length_drop, shake256_length, N]

end LeanKey.Spec
