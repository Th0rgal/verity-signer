/-
  Spec.Fast.Blocks: byte-level facts about the `List` sponge of `LeanKey.Keccak`: the bytes of a
  padded last block, of a whole block, and of a concatenation of 8-byte words.
-/
import LeanKey.Keccak

namespace Spec.Fast
open LeanKey.Keccak

theorem getD_modify (f : UInt8 → UInt8) : ∀ (l : List UInt8) (i j : Nat), j < l.length →
    (l.modify i f).getD j 0 = if i = j then f (l.getD j 0) else l.getD j 0
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | a :: l, 0, 0, _ => by rw [List.modify_zero_cons]; rfl
  | a :: l, 0, j + 1, _ => by
    rw [List.modify_zero_cons]
    split
    · next e => exact absurd e (Nat.succ_ne_zero j).symm
    · rfl
  | a :: l, i + 1, 0, _ => by
    rw [List.modify_succ_cons]
    split
    · next e => exact absurd e (Nat.succ_ne_zero i)
    · rfl
  | a :: l, i + 1, j + 1, h => by
    rw [List.modify_succ_cons]
    have ih := getD_modify f l i j (by simp at h; omega)
    have g1 : (a :: l.modify i f).getD (j + 1) 0 = (l.modify i f).getD j 0 := rfl
    have g2 : (a :: l).getD (j + 1) 0 = l.getD j 0 := rfl
    rw [g1, g2, ih]
    by_cases e : i = j
    · subst e; simp only [ite_true]
    · have e' : ¬ i + 1 = j + 1 := fun x => e (Nat.succ.inj x)
      simp only [e, e', ite_false]

theorem getD_pad0 (rem : List UInt8) (p : Nat) :
    (rem ++ List.replicate (rate - rem.length) 0).getD p 0 = rem.getD p 0 := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : p < rem.length
  · rw [List.getElem?_append_left h]
  · have h' : rem.length ≤ p := Nat.le_of_not_lt h
    rw [List.getElem?_append_right h', List.getElem?_replicate, List.getElem?_eq_none h']
    split <;> rfl

theorem length_pad0 (rem : List UInt8) (hr : rem.length < 136) :
    (rem ++ List.replicate (rate - rem.length) 0).length = 136 := by
  simp only [List.length_append, List.length_replicate, rate]; omega

theorem ite_symm_eq {α} (a b : Nat) {x y : α} :
    (if a = b then x else y) = (if b = a then x else y) := by
  by_cases h : a = b
  · subst h; rfl
  · rw [ite_cond_eq_false _ _ (eq_false h), ite_cond_eq_false _ _ (eq_false (fun e => h e.symm))]

theorem getD_padBlock (first : UInt8) (rem : List UInt8) (p : Nat) (hp : p < 136)
    (hr : rem.length < 136) :
    (padBlock first rem).getD p 0 =
      rem.getD p 0 ^^^ (if p = rem.length then first else 0) ^^^ (if p = 135 then 0x80 else 0) := by
  unfold padBlock
  have hl := length_pad0 rem hr
  rw [getD_modify _ _ _ _ (by rw [List.length_modify, hl]; exact hp),
    getD_modify _ _ _ _ (by rw [hl]; exact hp), getD_pad0 rem p]
  have r : rate - 1 = 135 := rfl
  rw [r, ite_symm_eq 135 p, ite_symm_eq rem.length p]
  by_cases a : p = 135
  · rw [ite_cond_eq_true _ _ (eq_true a), ite_cond_eq_true _ _ (eq_true a)]
    by_cases b : p = rem.length
    · rw [ite_cond_eq_true _ _ (eq_true b), ite_cond_eq_true _ _ (eq_true b)]; rfl
    · rw [ite_cond_eq_false _ _ (eq_false b), ite_cond_eq_false _ _ (eq_false b), UInt8.xor_zero]
      rfl
  · rw [ite_cond_eq_false _ _ (eq_false a), ite_cond_eq_false _ _ (eq_false a), UInt8.xor_zero]
    by_cases b : p = rem.length
    · rw [ite_cond_eq_true _ _ (eq_true b), ite_cond_eq_true _ _ (eq_true b)]
    · rw [ite_cond_eq_false _ _ (eq_false b), ite_cond_eq_false _ _ (eq_false b), UInt8.xor_zero]

theorem getD_take_drop (l : List UInt8) (b p : Nat) (hp : p < 136) :
    ((l.drop b).take rate).getD p 0 = l.getD (b + p) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, rate]
  split
  · rfl
  · next n => exact absurd hp n

theorem getD_drop (l : List UInt8) (b p : Nat) : (l.drop b).getD p 0 = l.getD (b + p) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem len_flatMap8 (f : Nat → List UInt8) (hf : ∀ i, (f i).length = 8) :
    ∀ n, ((List.range n).flatMap f).length = 8 * n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, len_flatMap8 f hf n]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hf]; omega

/-- Byte `p` of a concatenation of 8-byte words. -/
theorem getD_flatMap8 (f : Nat → List UInt8) (hf : ∀ i, (f i).length = 8) :
    ∀ (n p : Nat), p < 8 * n → ((List.range n).flatMap f).getD p 0 = (f (p / 8)).getD (p % 8) 0
  | 0, p, h => absurd h (by omega)
  | n + 1, p, h => by
    rw [List.range_succ, List.flatMap_append]
    simp only [List.getD_eq_getElem?_getD]
    have hl : ((List.range n).flatMap f).length = 8 * n := len_flatMap8 f hf n
    by_cases hp : p < 8 * n
    · rw [List.getElem?_append_left (by rw [hl]; exact hp)]
      have := getD_flatMap8 f hf n p hp
      simp only [List.getD_eq_getElem?_getD] at this
      exact this
    · rw [List.getElem?_append_right (by rw [hl]; omega), hl]
      have e : p / 8 = n := by omega
      rw [e]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      congr 2; omega

end Spec.Fast
