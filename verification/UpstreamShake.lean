import verification.Upstream

namespace LeanKey.Upstream

private theorem ofFn_entry {α : Type} {n : Nat} (f : Fin n → α) (j : Fin n) :
    (Vector.ofFn f)[j.val] = f j := by
  have loop (left : Nat) (acc : Array α) (bound : left ≤ n)
      (size : acc.size + left = n)
      (initialized : ∀ h : j.val < acc.size, acc[j.val] = f j)
      (inside : j.val < (Array.ofFn.go f acc left bound).size) :
      (Array.ofFn.go f acc left bound)[j.val] = f j := by
    induction left generalizing acc with
    | zero => exact initialized inside
    | succ left ih =>
      unfold Array.ofFn.go
      refine ih _ _ ?_ ?_ inside
      · rw [Array.size_push]; omega
      · intro h
        rw [Array.getElem_push]
        split
        · exact initialized ‹_›
        · apply congrArg f
          apply Fin.ext
          simp only [Array.size_push] at h
          dsimp
          omega
  apply loop n (Array.emptyWithCapacity n) (Nat.le_refl n) (Nat.zero_add n)
  intro h
  exact (Nat.not_lt_zero _ h).elim

theorem rateBytes_eq (state : Keccak.KeccakState) :
    Keccak.rateBytes state = (leanSphincs.Keccak.rateBytes state).toList := by
  apply List.ext_getElem (by rw [Spec.rateBytes_length, Vector.length_toList])
  intro i hi _
  have bound : i < 136 := (Spec.rateBytes_length state) ▸ hi
  have byte := _root_.Spec.Fast.getD_rateBytes state i bound
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at byte
  rw [show (Keccak.rateBytes state)[i] = _ from byte]
  simp only [leanSphincs.Keccak.rateBytes, Vector.getElem_toList]
  rw [ofFn_entry _ ⟨i, bound⟩]
  exact (_root_.Spec.Fast.getD_wordBytes (Keccak.lane state (i / 8)) (i % 8)
    (Nat.mod_lt _ (by decide))).symm

theorem squeeze_eq (more : Nat) (state : Keccak.KeccakState) :
    (Keccak.squeeze more state).flatten =
      (leanSphincs.Keccak.squeezeWith (m := Id) leanSphincs.Keccak.keccakF1600
        more state).flatMap Vector.toList := by
  induction more generalizing state with
  | zero =>
    change Keccak.rateBytes state ++ [] = (leanSphincs.Keccak.rateBytes state).toList ++ []
    rw [rateBytes_eq]
  | succ more ih =>
    change Keccak.rateBytes state ++ (Keccak.squeeze more (Keccak.keccakF1600 state)).flatten =
      (leanSphincs.Keccak.rateBytes state).toList ++
        (leanSphincs.Keccak.squeezeWith (m := Id) leanSphincs.Keccak.keccakF1600
          more (Keccak.keccakF1600 state)).flatMap Vector.toList
    rw [rateBytes_eq, ih]

theorem shake256_eq (data : List UInt8) (outputBytes : Nat) :
    Keccak.shake256 data outputBytes = (leanSphincs.Keccak.shake256 data outputBytes).toList := by
  let state := Keccak.absorb Keccak.shakePadFirst (data.length / Keccak.rate)
    (Vector.replicate 25 0) data
  let more := (outputBytes - 1) / Keccak.rate
  let bytes := (Keccak.squeeze more state).flatten
  have enough : outputBytes ≤ bytes.length := by
    change outputBytes ≤ (Keccak.squeeze more state).flatten.length
    rw [Spec.flatten_uniform (Spec.squeeze_uniform _ state).2, (Spec.squeeze_uniform _ state).1]
    simp only [more, Keccak.rate]
    omega
  unfold Keccak.shake256 leanSphincs.Keccak.shake256 leanSphincs.Keccak.shake256With
  change bytes.take outputBytes = (Vector.ofFn fun j : Fin outputBytes =>
    ((leanSphincs.Keccak.squeezeWith (m := Id) leanSphincs.Keccak.keccakF1600 more
      (leanSphincs.Keccak.absorbWith (m := Id) leanSphincs.Keccak.keccakF1600
        Keccak.shakePadFirst (data.length / Keccak.rate) (Vector.replicate 25 0) data)).flatMap
          Vector.toList).getD j.val 0).toList
  rw [← absorb_eq, ← squeeze_eq]
  change bytes.take outputBytes = (Vector.ofFn fun j : Fin outputBytes => bytes.getD j.val 0).toList
  apply List.ext_getElem (by rw [List.length_take_of_le enough, Vector.length_toList])
  intro i hi hout
  have inside : i < bytes.length := by simp only [List.length_take] at hi; omega
  simp only [Vector.length_toList] at hout
  rw [List.getElem_take, Vector.getElem_toList, ofFn_entry _ ⟨i, hout⟩]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some]

open LeanKey.Fast _root_.Spec.Fast

theorem sponge_shake_upstream (src dst : Region) (arena : Buf) :
    msgL (sponge Keccak.shakePadFirst src dst arena) dst =
      (leanSphincs.Keccak.shake256 (msgL arena src) dst.len.toNat).toList := by
  rw [sponge_shake256, shake256_eq]

end LeanKey.Upstream

#print axioms LeanKey.Upstream.sponge_shake_upstream
