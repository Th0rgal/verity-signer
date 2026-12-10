/-
  Spec.Fast.Absorb: the arena absorb `LeanKey.Fast.absorbF` refines `LeanKey.Keccak.absorb` on the
  message held by the source region (`absorbF_spec`).
-/
import Spec.Fast.Frame
import Spec.Fast.Blocks
import Spec.Fast.Permute

namespace Spec.Fast
open LeanKey.Fast LeanKey.Keccak

theorem inB_hi {s s' : Buf} (h : Hi s s') (r : Region) (dom : UInt8) (fin : Bool) (base p : UInt32) :
    inB s' r dom fin base p = inB s r dom fin base p := by
  simp only [inB, rdz_msg, msgL_hi h]

theorem lw_hi {s s' : Buf} (h : Hi s s') (r : Region) (dom : UInt8) (fin : Bool) (base i : UInt32) :
    lw s' r dom fin base i = lw s r dom fin base i := by
  simp only [lw, inB_hi h]

theorem lw_eq (s : Buf) (r : Region) (dom : UInt8) (fin : Bool) (base i : UInt32) (blk : List UInt8)
    (hb : ∀ k : UInt32, k < 8 → inB s r dom fin base (8 * i + k) = blk.getD (8 * i.toNat + k.toNat) 0) :
    lw s r dom fin base i = littleEndianLane blk i.toNat := by
  simp only [lw, littleEndianLane]
  rw [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide), hb 4 (by decide),
    hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]
  rfl

/-- `xorLanes` from `i`: high bytes kept, lanes `k ≥ i` below 17 XORed with block lane `k`, other
lanes kept. -/
theorem xorLanes_spec (r : Region) (dom : UInt8) (fin : Bool) (base : UInt32) (s : Buf) (i : UInt32) :
    Hi s (xorLanes r dom fin base s i) ∧
    ∀ k (hk : k < 50), ld (xorLanes r dom fin base s i) k hk =
      if i ≤ k ∧ k < 17 then ld s k hk ^^^ lw s r dom fin base k else ld s k hk := by
  unfold xorLanes
  split
  · next h =>
    have := h
    let s1 := st s i (ld s i (by idx) ^^^ lw s r dom fin base i) (by idx)
    have h1 : Hi s s1 := st_hi _ _ _ _
    have ih := xorLanes_spec r dom fin base s1 (i + 1)
    refine ⟨h1.trans ih.1, fun k hk => ?_⟩
    rw [ih.2 k hk, lw_hi h1]
    simp only [s1, ld_st]
    by_cases e : i = k
    · subst e
      have n1 : ¬ (i + 1 ≤ i ∧ i < 17) := fun ⟨a, _⟩ => by idx
      have y1 : i ≤ i ∧ i < 17 := ⟨UInt32.le_refl i, h⟩
      rw [ite_cond_eq_false _ _ (eq_false n1), ite_cond_eq_true _ _ (eq_true rfl),
        ite_cond_eq_true _ _ (eq_true y1)]
    · rw [ite_cond_eq_false _ _ (eq_false e)]
      have ne : i.toNat ≠ k.toNat := fun x => e (UInt32.toNat_inj.mp x)
      have iff : (i + 1 ≤ k ∧ k < 17) = (i ≤ k ∧ k < 17) :=
        propext ⟨fun ⟨a, b⟩ => ⟨by idx, b⟩, fun ⟨a, b⟩ => ⟨by idx, b⟩⟩
      simp only [iff]
  · next h =>
    refine ⟨Hi.refl _, fun k hk => ?_⟩
    have n : ¬ (i ≤ k ∧ k < 17) := fun ⟨a, b⟩ => h (by idx)
    rw [ite_cond_eq_false _ _ (eq_false n)]
termination_by 17 - i.toNat
decreasing_by idx



theorem view_eq_ofFn (s : Buf) (f : Fin 25 → UInt64) (h : ∀ i : Fin 25, lane (view s) i.val = f i) :
    view s = Vector.ofFn f := by
  apply vec_ext; intro n hn
  rw [h ⟨n, hn⟩, lane, getD_ofFn _ _ hn]

/-- XORing a block then permuting refines `absorbBlock` on any block whose bytes the arena
supplies. -/
theorem absorb_step (r : Region) (dom : UInt8) (fin : Bool) (base : UInt32) (s : Buf) (blk : List UInt8)
    (hb : ∀ p : UInt32, p < 136 → inB s r dom fin base p = blk.getD p.toNat 0) :
    view (permute (xorLanes r dom fin base s 0)) = absorbBlock (view s) blk ∧
    Hi s (permute (xorLanes r dom fin base s 0)) := by
  have X := xorLanes_spec r dom fin base s 0
  refine ⟨?_, X.1.trans (permute_hi _)⟩
  rw [permute_view, absorbBlock]
  refine congrArg keccakF1600 ?_
  apply view_eq_ofFn
  intro i
  have hi : UInt32.ofNat i.val < 25 := by rw [UInt32.lt_iff_toNat_lt]; simp; omega
  have en : (UInt32.ofNat i.val).toNat = i.val := by simp; omega
  rw [lane_view' _ _ i.isLt, X.2, lane_view' _ _ i.isLt]
  by_cases c : i.val < 17
  · have c' : (0 : UInt32) ≤ UInt32.ofNat i.val ∧ UInt32.ofNat i.val < 17 :=
      ⟨UInt32.zero_le, by rw [UInt32.lt_iff_toNat_lt, en]; exact c⟩
    rw [ite_cond_eq_true _ _ (eq_true c'), ite_cond_eq_true _ _ (eq_true c)]
    congr 1
    rw [lw_eq s r dom fin base _ blk, en]
    intro k hk
    have := UInt32.lt_iff_toNat_lt.mp hk
    rw [hb _ (by idx)]
    congr 1; idx
  · have c' : ¬ ((0 : UInt32) ≤ UInt32.ofNat i.val ∧ UInt32.ofNat i.val < 17) :=
      fun ⟨_, b⟩ => c (by rw [UInt32.lt_iff_toNat_lt, en] at b; exact b)
    rw [ite_cond_eq_false _ _ (eq_false c'), ite_cond_eq_false _ _ (eq_false c)]


theorem len_msgL (s : Buf) (r : Region) : (msgL s r).length = r.len.toNat := by
  simp only [msgL, List.length_map, List.length_range]

/-- `absorbF` from `base` refines `absorb` on the rest of the message. -/
theorem absorbF_spec (r : Region) (dom : UInt8) :
    ∀ (n : Nat) (s : Buf) (base : UInt32), r.len.toNat - base.toNat < 136 * (n + 1) →
    base.toNat ≤ r.len.toNat →
    view (absorbF r dom s base) =
      absorb dom ((r.len.toNat - base.toNat) / rate) (view s) ((msgL s r).drop base.toNat) ∧
    Hi s (absorbF r dom s base)
  | n, s, base, hn, hb => by
    unfold absorbF
    split
    · next h =>
      have h := (whole_iff base r.len).mp h
      have hlen := r.len.toNat_lt
      have e1 : (r.len.toNat - base.toNat) / rate = (r.len.toNat - (base + 136).toNat) / rate + 1 := by
        simp only [rate]; idx
      have step := absorb_step r dom false base s ((msgL s r).drop base.toNat |>.take rate) (by
        intro p hp
        rw [getD_take_drop _ _ _ (UInt32.lt_iff_toNat_lt.mp hp)]
        simp only [inB, rdz_msg, Bool.false_eq_true, ite_false]
        congr 1; idx)
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by
        cases n with
        | zero => exfalso; omega
        | succ m => rfl⟩
      have ih := absorbF_spec r dom n' (permute (xorLanes r dom false base s 0)) (base + 136)
        (by idx) (by idx)
      refine ⟨?_, step.2.trans ih.2⟩
      have e5 : base.toNat + rate = (base + 136).toNat := by simp only [rate]; idx
      rw [ih.1, e1, absorb, step.1, msgL_hi step.2, List.drop_drop, e5]
      done
    · next h =>
      have h : r.len.toNat < base.toNat + 136 :=
        Nat.lt_of_not_le fun x => h ((whole_iff base r.len).mpr x)
      have hlt : (r.len.toNat - base.toNat) / rate = 0 := by simp only [rate]; omega
      have step := absorb_step r dom true base s (padBlock dom ((msgL s r).drop base.toNat)) (by
        intro p hp
        have hp' := UInt32.lt_iff_toNat_lt.mp hp
        have hl : ((msgL s r).drop base.toNat).length < 136 := by
          rw [List.length_drop, len_msgL]; omega
        rw [getD_padBlock _ _ _ (by idx) hl, getD_drop]
        simp only [inB, ite_true, rdz_msg]
        have hlen := r.fits; unfold arena at hlen
        have e2 : (base + p).toNat = base.toNat + p.toNat := by idx
        rw [e2, List.length_drop, len_msgL]
        have e3 : (base + p = r.len) = (p.toNat = r.len.toNat - base.toNat) :=
          propext ⟨fun x => by have := congrArg UInt32.toNat x; omega,
            fun x => UInt32.toNat_inj.mp (by omega)⟩
        have e4 : (p = 135) = (p.toNat = 135) :=
          propext ⟨fun x => by subst x; rfl, fun x => UInt32.toNat_inj.mp x⟩
        simp only [e3, e4])
      refine ⟨?_, step.2⟩
      rw [hlt, absorb, step.1]
      done
termination_by n => n
decreasing_by omega

end Spec.Fast
