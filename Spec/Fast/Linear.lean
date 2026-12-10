/-
  Spec.Fast.Linear: lemmas about the `List`/`Vector` Keccak of `LeanKey.Keccak` used by the
  refinement proof of the buffer permutation: lane reads of `Vector.ofFn` without
  `Classical.choice`, and the theta-rho-pi step lane by lane.
-/
import LeanKey.Keccak

namespace Spec.Fast
open LeanKey.Keccak

theorem go_size {α} {n : Nat} (f : Fin n → α) : ∀ (i : Nat) (acc : Array α) (h : i ≤ n),
    (Array.ofFn.go f acc i h).size = acc.size + i
  | 0, acc, h => by simp [Array.ofFn.go]
  | i + 1, acc, h => by
    unfold Array.ofFn.go
    rw [go_size f i _ _, Array.size_push]; omega

theorem go_prefix {α} {n : Nat} (f : Fin n → α) : ∀ (i : Nat) (acc : Array α) (h : i ≤ n) (k : Nat)
    (hk : k < (Array.ofFn.go f acc i h).size) (hka : k < acc.size),
    (Array.ofFn.go f acc i h)[k] = acc[k]
  | 0, acc, h, k, hk, hka => rfl
  | i + 1, acc, h, k, hk, hka => by
    have e : Array.ofFn.go f acc (i + 1) h =
        Array.ofFn.go f (acc.push (f ⟨n - i - 1, by omega⟩)) i (by omega) := rfl
    simp only [e] at hk ⊢
    rw [go_prefix f i _ _ k hk (by rw [Array.size_push]; omega), Array.getElem_push_lt]

theorem go_get {α} {n : Nat} (f : Fin n → α) : ∀ (i : Nat) (acc : Array α) (h : i ≤ n) (k : Nat)
    (hk : k < (Array.ofFn.go f acc i h).size) (hacc : acc.size + i = n) (hka : acc.size ≤ k),
    (Array.ofFn.go f acc i h)[k] = f ⟨k, by rw [go_size] at hk; omega⟩
  | 0, acc, h, k, hk, hacc, hka => by
    exfalso; rw [go_size] at hk; omega
  | i + 1, acc, h, k, hk, hacc, hka => by
    have e : Array.ofFn.go f acc (i + 1) h = Array.ofFn.go f (acc.push (f ⟨n - i - 1, by omega⟩)) i (by omega) := rfl
    simp only [e] at hk ⊢
    by_cases hk' : k = acc.size
    · subst hk'
      rw [go_prefix f i _ _ _ hk (by rw [Array.size_push]; omega), Array.getElem_push_eq]
      congr 2; omega
    · exact go_get f i _ _ k hk (by rw [Array.size_push]; omega) (by rw [Array.size_push]; omega)

theorem getElem_ofFn' {α} {n : Nat} (f : Fin n → α) (k : Nat) (hk : k < (Array.ofFn f).size) :
    (Array.ofFn f)[k] = f ⟨k, by rw [Array.ofFn, go_size] at hk; simpa using hk⟩ :=
  go_get f n _ _ k hk (by simp) (by simp)
theorem lane_eq (a : KeccakState) (i : Nat) (h : i < 25) : lane a i = a[i] := by
  simp [lane, Array.getD, h]
theorem scatter (f : Nat → Nat) (g : Nat → UInt64) (n : Nat) (init : KeccakState) (k : Nat) (hk : k < n)
    (hf : ∀ i j, i < n → j < n → f i = f j → i = j) (hlt : f k < 25) :
    lane ((List.range n).foldl (fun b i => b.setIfInBounds (f i) (g i)) init) (f k) = g k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [lane_eq _ _ hlt, Vector.getElem_setIfInBounds]
    by_cases hkn : k = n
    · subst hkn; simp
    · have hne : f n ≠ f k := fun e => hkn (hf _ _ (by omega) (by omega) e.symm)
      simp only [hne, ite_false]
      rw [← lane_eq _ _ hlt]
      exact ih k (by omega) (fun i j hi hj => hf i j (by omega) (by omega)) hlt
theorem piInjF : ∀ i j : Fin 25, keccakPi i = keccakPi j → i = j := by decide
theorem piLt : ∀ i : Fin 25, keccakPi i < 25 := by decide
theorem getD_ofFn {n : Nat} (f : Fin n → UInt64) (x : Nat) (h : x < n) :
    (Vector.ofFn f).toArray.getD x 0 = f ⟨x, h⟩ := by
  simp only [Array.getD, Vector.size_toArray, h, dite_true]
  exact getElem_ofFn' f x _
/-- theta then rho of source lane k. -/
def tr (a : KeccakState) (k : Nat) : UInt64 :=
  let c := fun x => lane a x ^^^ lane a (x+5) ^^^ lane a (x+10) ^^^ lane a (x+15) ^^^ lane a (x+20)
  rot (lane a k ^^^ c ((k + 4) % 5) ^^^ rot (c ((k + 1) % 5)) 1) (keccakRho.getD k 0)
theorem linear_pi (a : KeccakState) (k : Nat) (hk : k < 25) : lane (linear a) (keccakPi k) = tr a k := by
  unfold linear
  simp only []
  rw [scatter keccakPi _ 25 _ k hk (fun i j hi hj e => congrArg Fin.val (piInjF ⟨i,hi⟩ ⟨j,hj⟩ e)) (piLt ⟨k,hk⟩)]
  simp only [tr]
  rw [lane, getD_ofFn _ _ hk, getD_ofFn _ _ (Nat.mod_lt _ (by decide)), getD_ofFn _ _ (Nat.mod_lt _ (by decide))]

end Spec.Fast
