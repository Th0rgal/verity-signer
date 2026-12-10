/-
  Spec.Fast.Frame: what the arena operations leave alone. Lane writes and the permutation keep
  every byte from 400 on (`Hi`), and writes from 400 on keep the lanes (`Lo`), so the message
  region survives hashing and the state survives output writes.
-/
import LeanKey.Fast.Sponge
import Spec.Fast.Permute

namespace Spec.Fast
open LeanKey.Fast

/-- Byte `q` of the arena. -/
def at_ (s : Buf) (q : Nat) : UInt8 := s.data.data.getD q 0

/-- `s'` keeps every byte of `s` from 400 on. -/
def Hi (s s' : Buf) : Prop := ∀ q, 400 ≤ q → at_ s' q = at_ s q

theorem Hi.refl (s : Buf) : Hi s s := fun _ _ => rfl
theorem Hi.trans {a b c : Buf} (h1 : Hi a b) (h2 : Hi b c) : Hi a c :=
  fun q hq => (h2 q hq).trans (h1 q hq)

theorem getD_set (d : Array UInt8) (i : Nat) (v : UInt8) (h : i < d.size) (q : Nat) :
    (d.set i v h).getD q 0 = if i = q then v else d.getD q 0 := by
  unfold Array.getD
  have hs : (d.set i v h).size = d.size := Array.size_set ..
  split
  · next hq' =>
    have hq : q < d.size := hs ▸ hq'
    have g := Array.getElem_set (xs := d) (v := v) h hq'
    change (d.set i v h)[q] = _
    rw [g]
    split
    · rfl
    · rfl
  · next hq' =>
    have : i ≠ q := fun e => hq' (by rw [hs]; omega)
    split
    · next e => exact absurd e this
    · split
      · next hq => exact absurd (hs ▸ hq) hq'
      · rfl

theorem at_uset (s : Buf) (i : USize) (v : UInt8) (h) (hs) (q : Nat) :
    at_ ⟨s.data.uset i v h, hs⟩ q = if i.toNat = q then v else at_ s q := by
  simp only [at_, ByteArray.uset]; exact getD_set _ _ _ _ q

theorem put_hi (s : Buf) (i k : UInt32) (v : UInt64) (h : i < 50) (hk : k < 8) :
    Hi s (put s i k v h hk) := by
  intro q hq
  simp only [put]
  rw [at_uset]
  have := off h hk
  have := UInt32.lt_iff_toNat_lt.mp h
  have := UInt32.lt_iff_toNat_lt.mp hk
  simp only [UInt32.reduceToNat] at *
  split
  · omega
  · rfl

theorem st_hi (s : Buf) (i : UInt32) (v : UInt64) (h : i < 50) : Hi s (st s i v h) := by
  simp only [st]
  exact (put_hi _ _ _ _ _ _).trans <| (put_hi _ _ _ _ _ _).trans <| (put_hi _ _ _ _ _ _).trans <|
    (put_hi _ _ _ _ _ _).trans <| (put_hi _ _ _ _ _ _).trans <| (put_hi _ _ _ _ _ _).trans <|
    (put_hi _ _ _ _ _ _).trans (put_hi _ _ _ _ _ _)

theorem trp_hi (s : Buf) (i : UInt32) : Hi s (trp s i) := by
  unfold trp
  split
  · exact (st_hi _ _ _ _).trans (trp_hi _ _)
  · exact Hi.refl _
termination_by 25 - i.toNat
decreasing_by idx

theorem chiF_hi (s : Buf) (i : UInt32) : Hi s (chiF s i) := by
  unfold chiF
  split
  · exact (st_hi _ _ _ _).trans (chiF_hi _ _)
  · exact Hi.refl _
termination_by 25 - i.toNat
decreasing_by idx

theorem roundsF_hi (s : Buf) (r : UInt32) : Hi s (roundsF s r) := by
  unfold roundsF
  split
  · next h =>
    exact ((trp_hi _ _).trans (chiF_hi _ _)).trans ((st_hi _ _ _ _).trans (roundsF_hi _ _))
  · exact Hi.refl _
termination_by 24 - r.toNat
decreasing_by idx

theorem permute_hi (s : Buf) : Hi s (permute s) := roundsF_hi s 0


theorem uget_at (s : Buf) (i : USize) (h) : s.data.uget i h = at_ s i.toNat := by
  rcases s with ⟨⟨d⟩, hs⟩
  simp only [ByteArray.uget, at_, Array.getD]
  split
  · rfl
  · next n => exact absurd h n

/-- `s'` keeps every byte of `s` below 400 (the lanes). -/
def Lo (s s' : Buf) : Prop := ∀ q, q < 400 → at_ s' q = at_ s q

theorem ld_lo {s s' : Buf} (h : Lo s s') (i : UInt32) (hi : i < 50) : ld s' i hi = ld s i hi := by
  have e : ∀ k (hk : k < 8), byte s' i k hi hk = byte s i k hi hk := by
    intro k hk
    simp only [byte, uget_at]
    rw [h _ (by rw [off hi hk]; idx)]
  simp only [ld, e]

theorem view_lo {s s' : Buf} (h : Lo s s') : view s' = view s := by
  simp only [view, ld_lo h]

/-- The message held by region `r`. -/
def msgL (s : Buf) (r : Region) : List UInt8 :=
  (List.range r.len.toNat).map fun q => at_ s (r.off.toNat + q)

theorem msgL_hi {s s' : Buf} (h : Hi s s') (r : Region) : msgL s' r = msgL s r := by
  simp only [msgL]
  apply List.map_congr_left
  intro q _
  exact h _ (by have := r.low; omega)

theorem rd_at (s : Buf) (r : Region) (j : UInt32) (h : j < r.len) :
    rd s r j h = at_ s (r.off.toNat + j.toNat) := by
  simp only [rd, uget_at]
  have := r.fits; have := UInt32.lt_iff_toNat_lt.mp h
  congr 1; simp only [UInt32.toNat_toUSize, UInt32.toNat_add]; unfold arena at *; omega

theorem rdz_msg (s : Buf) (r : Region) (q : UInt32) :
    rdz s r q = (msgL s r).getD q.toNat 0 := by
  simp only [rdz, msgL, List.getD_eq_getElem?_getD, List.getElem?_map]
  split
  · next h =>
    rw [List.getElem?_range (UInt32.lt_iff_toNat_lt.mp h)]
    simp only [Option.map_some, Option.getD_some, rd_at]
  · next h =>
    have : r.len.toNat ≤ q.toNat :=
      Nat.le_of_not_lt fun x => h (UInt32.lt_iff_toNat_lt.mpr x)
    rw [List.getElem?_eq_none (by rw [List.length_range]; exact this)]
    rfl

end Spec.Fast
