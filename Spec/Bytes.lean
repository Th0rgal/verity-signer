/-
  Spec.Bytes: byte lengths, big-endian encodings, chunks, secrets and trees of the pinned scheme.

  Every lemma is proved against the definitions of `LeanKey.Params`, `LeanKey.Wots` and
  `LeanKey.Keccak`; nothing here assumes anything about hash collisions.
-/

import LeanKey.Scheme

namespace LeanKey.Spec

open LeanKey

/-! ### Uniform lists -/

def Uniform (c : Nat) (l : List Bytes) : Prop := ∀ x ∈ l, x.length = c

theorem uniform_map_on {α : Type} {c : Nat} (l : List α) (f : α → Bytes)
    (h : ∀ a ∈ l, (f a).length = c) : Uniform c (l.map f) := by
  intro x hx
  rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
  exact h a ha

theorem flatten_uniform {c : Nat} : ∀ {l : List Bytes}, Uniform c l → l.flatten.length = l.length * c
  | [], _ => by simp
  | a :: l, h => by
      have ha : a.length = c := h a (by simp)
      have hl : Uniform c l := fun y hy => h y (by simp [hy])
      simp only [List.flatten_cons, List.length_append, List.length_cons, ha, flatten_uniform hl,
        Nat.succ_mul]
      omega

theorem getD_length {c : Nat} : ∀ {l : List Bytes}, Uniform c l → ∀ {i : Nat}, i < l.length →
    (l.getD i []).length = c
  | [], _, _, h => by simp at h
  | a :: _, h, 0, _ => h a (by simp)
  | a :: l, h, i + 1, hi => by
      simp only [List.getD_cons_succ]
      exact getD_length (fun y hy => h y (by simp [hy])) (by simp at hi; omega)

theorem mem_zipIdx_fst {α : Type} : ∀ {l : List α} {i : Nat} {p : α × Nat}, p ∈ l.zipIdx i → p.1 ∈ l
  | [], _, _, h => nomatch h
  | a :: l, i, p, h => by
      rw [List.zipIdx_cons, List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · exact List.mem_cons_of_mem a (mem_zipIdx_fst h)

theorem getD_append_left {α : Type} : ∀ (l₁ l₂ : List α) (i : Nat) (d : α), i < l₁.length →
    (l₁ ++ l₂).getD i d = l₁.getD i d
  | [], _, _, _, h => by simp at h
  | _ :: _, _, 0, _, _ => by simp
  | b :: l₁, l₂, i + 1, d, h => by
      simp only [List.cons_append, List.getD_cons_succ, List.length_cons] at h ⊢
      exact getD_append_left l₁ l₂ i d (by omega)

theorem getD_append_last {α : Type} : ∀ (l : List α) (a d : α) (n : Nat), n = l.length →
    (l ++ [a]).getD n d = a
  | [], _, _, n, hn => by subst hn; simp
  | b :: l, a, d, n, hn => by
      subst hn
      simp only [List.cons_append, List.length_cons, List.getD_cons_succ]
      exact getD_append_last l a d l.length rfl

theorem getLastD_append_singleton {α : Type} : ∀ (l : List α) (a d : α), (l ++ [a]).getLastD d = a
  | [], _, _ => by simp only [List.nil_append, List.getLastD_cons, List.getLastD_nil]
  | b :: l, a, d => by
      simp only [List.cons_append, List.getLastD_cons]
      exact getLastD_append_singleton l a b

/-! ### Bytes -/

private theorem sum_replicate (n c : Nat) : (List.replicate n c).sum = n * c := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul]; omega

theorem digestBytes_length (d : Keccak.Digest256) : (Keccak.digestBytes d).length = 32 := by
  simp only [Keccak.digestBytes, Keccak.wordBytes, List.length_flatMap, List.length_map,
    List.length_range, List.map_const', Vector.length_toList, sum_replicate]

theorem keccak256_length (data : Bytes) : (keccak256 data).length = 32 :=
  digestBytes_length (Keccak.keccak256 data)

theorem be_length (width x : Nat) : (be width x).length = width := by simp [be]

theorem th_length (P address x : Bytes) : (th P address x).length = N := by
  simp [th, List.length_take, keccak256_length, N]

theorem wordBytes_length (w : UInt64) : (Keccak.wordBytes w).length = 8 := by
  simp [Keccak.wordBytes]

theorem rateBytes_length (state : Keccak.KeccakState) : (Keccak.rateBytes state).length = 136 := by
  simp only [Keccak.rateBytes, List.length_flatMap, List.length_range, List.map_const',
    wordBytes_length, sum_replicate]

theorem squeeze_uniform (k : Nat) (state : Keccak.KeccakState) :
    (Keccak.squeeze k state).length = k + 1 ∧ Uniform 136 (Keccak.squeeze k state) := by
  induction k generalizing state with
  | zero =>
      refine ⟨by simp [Keccak.squeeze], ?_⟩
      intro x hx
      simp only [Keccak.squeeze, List.mem_singleton] at hx
      rw [hx]
      exact rateBytes_length state
  | succ k ih =>
      have ih' := ih (Keccak.keccakF1600 state)
      refine ⟨by simp [Keccak.squeeze, ih'.1], ?_⟩
      intro x hx
      simp only [Keccak.squeeze, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact rateBytes_length state
      · exact ih'.2 x hx

theorem shake256_length (data : Bytes) (n : Nat) : (shake256 data n).length = n := by
  unfold shake256 Keccak.shake256
  generalize Keccak.absorb Keccak.shakePadFirst (data.length / Keccak.rate)
    (Vector.replicate 25 0) data = state
  have h := squeeze_uniform ((n - 1) / Keccak.rate) state
  rw [List.length_take, flatten_uniform h.2, h.1, show Keccak.rate = 136 from rfl]
  omega

/-! ### Big-endian encodings and addresses -/

private theorem foldl_shift (xs : Bytes) (n : Nat) :
    xs.foldl (fun acc b => 256 * acc + b.toNat) n =
      256 ^ xs.length * n + xs.foldl (fun acc b => 256 * acc + b.toNat) 0 := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.length_cons, Nat.pow_succ, Nat.mul_zero, Nat.zero_add]
      rw [ih (256 * n + x.toNat), ih x.toNat, Nat.mul_add, Nat.mul_assoc]
      omega
theorem be_succ (w x : Nat) : be (w + 1) x = (x / 256 ^ w).toUInt8 :: be w x := by
  simp [be, List.range_succ]
/-- `Nat.mod_mul` for the modulus `a * 256`, proved locally: the core lemma depends on
    `Classical.choice`, which the axiom gate forbids. -/
private theorem mod_mul_256 (x a : Nat) (ha : 0 < a) :
    x % (a * 256) = a * ((x / a) % 256) + x % a := by
  have e1 : x = a * (x / a) + x % a := (Nat.div_add_mod x a).symm
  have e2 : x / a = 256 * ((x / a) / 256) + (x / a) % 256 := (Nat.div_add_mod (x / a) 256).symm
  have hm : a * (256 * ((x / a) / 256) + (x / a) % 256)
      = a * 256 * ((x / a) / 256) + a * ((x / a) % 256) := by
    rw [Nat.mul_add, Nat.mul_assoc]
  have hx : x = a * 256 * ((x / a) / 256) + (a * ((x / a) % 256) + x % a) := by
    calc x = a * (x / a) + x % a := e1
      _ = a * (256 * ((x / a) / 256) + (x / a) % 256) + x % a :=
        congrArg (fun q => a * q + x % a) e2
      _ = a * 256 * ((x / a) / 256) + (a * ((x / a) % 256) + x % a) := by
        rw [hm, Nat.add_assoc]
  have hlt : a * ((x / a) % 256) + x % a < a * 256 := by
    have g1 : x % a < a := Nat.mod_lt x ha
    have g2 : (x / a) % 256 ≤ 255 := by
      have := Nat.mod_lt (x / a) (show 0 < 256 by decide); omega
    have g3 : a * ((x / a) % 256) ≤ a * 255 := Nat.mul_le_mul_left a g2
    have g4 : a * 256 = a * 255 + a := by
      rw [show (256 : Nat) = 255 + 1 from rfl, Nat.mul_add, Nat.mul_one]
    omega
  have hgoal : x % (a * 256)
      = (a * 256 * ((x / a) / 256) + (a * ((x / a) % 256) + x % a)) % (a * 256) := by
    rw [← hx]
  rw [hgoal, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
theorem toNat_be (w x : Nat) : toNat (be w x) = x % 256 ^ w := by
  induction w with
  | zero => simp [be, toNat, Nat.mod_one]
  | succ w ih =>
      have h : toNat (be (w + 1) x) = 256 ^ w * ((x / 256 ^ w) % 256) + x % 256 ^ w := by
        rw [be_succ]
        simp only [toNat, List.foldl_cons]
        rw [show 256 * 0 + (x / 256 ^ w).toUInt8.toNat = (x / 256 ^ w) % 256 by
          simp [UInt8.toNat_ofNat']]
        rw [foldl_shift (be w x) ((x / 256 ^ w) % 256), be_length, ← toNat, ih]
      have hpos : 0 < 256 ^ w := Nat.pow_pos (by decide)
      have hstep : 256 ^ (w + 1) = 256 ^ w * 256 := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [h, hstep, mod_mul_256 x (256 ^ w) hpos]
theorem be_injective {w x y : Nat} (hx : x < 256 ^ w) (hy : y < 256 ^ w) (h : be w x = be w y) :
    x = y := by
  have h' := congrArg toNat h
  rw [toNat_be, toNat_be, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h'
  exact h'
theorem adrs_length (l t ty kp w2 w3 : Nat) : (adrs l t ty kp w2 w3).length = 22 := by
  simp [adrs, be_length]
theorem adrs_injective {l₁ t₁ y₁ k₁ a₁ b₁ l₂ t₂ y₂ k₂ a₂ b₂ : Nat}
    (hl₁ : l₁ < 256) (hl₂ : l₂ < 256) (ht₁ : t₁ < 256 ^ 8) (ht₂ : t₂ < 256 ^ 8)
    (hy₁ : y₁ < 256) (hy₂ : y₂ < 256) (hk₁ : k₁ < 256 ^ 4) (hk₂ : k₂ < 256 ^ 4)
    (ha₁ : a₁ < 256 ^ 4) (ha₂ : a₂ < 256 ^ 4) (hb₁ : b₁ < 256 ^ 4) (hb₂ : b₂ < 256 ^ 4)
    (h : adrs l₁ t₁ y₁ k₁ a₁ b₁ = adrs l₂ t₂ y₂ k₂ a₂ b₂) :
    l₁ = l₂ ∧ t₁ = t₂ ∧ y₁ = y₂ ∧ k₁ = k₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  unfold adrs at h
  obtain ⟨h, h6⟩ := List.append_inj h (by simp [be_length])
  obtain ⟨h, h5⟩ := List.append_inj h (by simp [be_length])
  obtain ⟨h, h4⟩ := List.append_inj h (by simp [be_length])
  obtain ⟨h, h3⟩ := List.append_inj h (by simp [be_length])
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [be_length])
  exact ⟨be_injective hl₁ hl₂ h1, be_injective ht₁ ht₂ h2, be_injective hy₁ hy₂ h3,
    be_injective hk₁ hk₂ h4, be_injective ha₁ ha₂ h5, be_injective hb₁ hb₂ h6⟩
theorem take_left_be (w x : Nat) (rest : Bytes) : (be w x ++ rest).take w = be w x := by
  simp [be_length]
theorem append_cancel_suffix {α : Type} {b₁ b₂ c : List α} (h : b₁ ++ c = b₂ ++ c) : b₁ = b₂ := by
  have h' : c.reverse ++ b₁.reverse = c.reverse ++ b₂.reverse := by
    simpa [List.reverse_append] using congrArg List.reverse h
  obtain ⟨_, h''⟩ := List.append_inj h' rfl
  have h''' := congrArg List.reverse h''
  simpa using h'''
theorem append_inj_mid {α : Type} {a b₁ b₂ c : List α} (h : a ++ b₁ ++ c = a ++ b₂ ++ c) :
    b₁ = b₂ := by
  simp only [List.append_assoc] at h
  exact append_cancel_suffix (List.append_inj h rfl).2
def occurs (s t : Bytes) : Bool :=
  (List.range (t.length + 1)).any fun i => decide ((t.drop i).take s.length = s)

/-! ### Chunks and secrets -/


theorem chunks_length (x : Bytes) (size : Nat) (hs : size ≠ 0) :
    (chunks x size).length = (x.length + size - 1) / size := by
  simp [chunks, hs]

theorem mem_chunks {x c : Bytes} {size : Nat} (hs : size ≠ 0) (h : c ∈ chunks x size) :
    ∃ i < (x.length + size - 1) / size, (x.drop (i * size)).take size = c := by
  simp only [chunks, hs, ↓reduceIte, List.mem_map, List.mem_range] at h
  exact h

theorem chunks_uniform {x : Bytes} {count : Nat} (hx : x.length = count * N) :
    Uniform N (chunks x N) := by
  intro c hc
  rcases mem_chunks (by decide) hc with ⟨i, hi, rfl⟩
  simp only [List.length_take, List.length_drop]
  rw [show N = 18 from rfl] at hi hx ⊢
  omega

theorem secrets_uniform (P S : Bytes) (count : Nat) (address : Bytes) :
    Uniform N (secrets P S count address) ∧ (secrets P S count address).length = count := by
  refine ⟨chunks_uniform (shake256_length _ (count * N)), ?_⟩
  simp only [secrets, chunks_length _ N (by decide), shake256_length]
  rw [show N = 18 from rfl]
  omega

/-! ### WOTS+C -/

theorem chain_length (P : Bytes) (layer tree leaf i : Nat) (value : Bytes) (start stop : Nat)
    (hv : value.length = N) : (chain P layer tree leaf i value start stop).length = N := by
  unfold chain
  suffices ∀ (l : List Nat) (v : Bytes), v.length = N →
      (l.foldl (fun v j => th P (adrs layer tree CHAIN leaf i j) v) v).length = N from
    this _ value hv
  intro l
  induction l with
  | nil => intro v hv; exact hv
  | cons j l ih => intro v hv; simp only [List.foldl_cons]; exact ih _ (th_length _ _ _)

theorem wotsSign_length {P S : Bytes} {layer tree leaf : Nat} {M sig : Bytes}
    (h : wotsSign P S layer tree leaf M = some sig) : sig.length = 4 + V * N := by
  unfold wotsSign at h
  cases hc : wotsCounter P layer tree leaf M ATTEMPTS 0 with
  | none => simp [hc] at h
  | some p =>
      simp only [hc, Option.some.injEq] at h
      rcases p with ⟨c, x⟩
      subst h
      have hs : Uniform N (wotsSecrets P S layer tree leaf) ∧
          (wotsSecrets P S layer tree leaf).length = V :=
        secrets_uniform P S V (adrs layer tree WOTS_PRF leaf)
      have hv : Uniform N ((wotsSecrets P S layer tree leaf).zipIdx.map fun (start, i) =>
          chain P layer tree leaf i start 0 (x.getD i 0)) :=
        uniform_map_on _ _ fun p hp =>
          chain_length P layer tree leaf p.2 p.1 0 (x.getD p.2 0) (hs.1 p.1 (mem_zipIdx_fst hp))
      simp only [List.length_append, be_length, flatten_uniform hv, List.length_map,
        List.length_zipIdx, hs.2]

/-! ### Merkle trees -/

theorem merkle_levels (node : Nat → Nat → Bytes → Bytes) :
    ∀ (h : Nat) (leaves : List Bytes), (merkle node h leaves).length = h + 1
  | 0, _ => rfl
  | h + 1, leaves => by
      simp [merkle, merkle_levels node h leaves]

theorem merkle_last (node : Nat → Nat → Bytes → Bytes) (hnode : ∀ z i x, (node z i x).length = N) :
    ∀ (h : Nat) (leaves : List Bytes), Uniform N leaves →
      ((merkle node h leaves).getLastD []).length = leaves.length / 2 ^ h ∧
        Uniform N ((merkle node h leaves).getLastD [])
  | 0, leaves, hl => by
      simp only [merkle, List.getLastD_cons, List.getLastD_nil]
      exact ⟨by simp [Nat.div_one], hl⟩
  | h + 1, leaves, hl => by
      simp only [merkle, getLastD_append_singleton]
      refine ⟨?_, uniform_map_on _ _ fun _ _ => hnode _ _ _⟩
      simp only [List.length_map, List.length_range]
      rw [(merkle_last node hnode h leaves hl).1, Nat.div_div_eq_div_mul, Nat.pow_succ]

theorem merkle_level (node : Nat → Nat → Bytes → Bytes) (hnode : ∀ z i x, (node z i x).length = N) :
    ∀ (h : Nat) (leaves : List Bytes), Uniform N leaves → ∀ z ≤ h,
      ((merkle node h leaves).getD z []).length = leaves.length / 2 ^ z ∧
        Uniform N ((merkle node h leaves).getD z [])
  | 0, leaves, hl, z, hz => by
      have hz0 : z = 0 := by omega
      subst hz0
      simp only [merkle, List.getD_cons_zero]
      exact ⟨by simp [Nat.div_one], hl⟩
  | h + 1, leaves, hl, z, hz => by
      simp only [merkle]
      by_cases hlt : z ≤ h
      · rw [getD_append_left (merkle node h leaves) _ z [] (by rw [merkle_levels]; omega)]
        exact merkle_level node hnode h leaves hl z hlt
      · have hzEq : z = h + 1 := by omega
        subst hzEq
        rw [getD_append_last _ _ _ (h + 1) (by rw [merkle_levels])]
        refine ⟨?_, uniform_map_on _ _ fun _ _ => hnode _ _ _⟩
        simp only [List.length_map, List.length_range]
        rw [(merkle_last node hnode h leaves hl).1, Nat.div_div_eq_div_mul, Nat.pow_succ]

end LeanKey.Spec
