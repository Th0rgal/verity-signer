import Spec.Fast.Counter
import Spec.Fast.Index

namespace Spec.Fast

open LeanKey.Fast LeanKey.Keccak
open LeanKey (be N SecretKey Bytes FRAME randomizer)

def selected (s : Buf) : Option (Bytes × Nat × List Nat) :=
  if at_ s 646 = 0 then some (bytesAt s 23000 18, (indexF s).toNat,
    (List.range 16).map fun column => (forsIndex s column.toUInt32).toNat)
  else none

private theorem accepted (s : Buf) (clean : at_ s 646 = 0) :
    selected (copy s 700 23000 18) = some (bytesAt s 700 18, (indexF s).toNat,
      (List.range 16).map fun column => (forsIndex s column.toUInt32).toNat) := by
  have written := copy_spec s 700 23000 18 (by decide) (by decide) (by decide)
  simp only [UInt32.reduceToNat] at written
  rw [selected, written.frame 646 (.inl (by decide)), clean, ite_eq_left rfl, written.bytes]
  congr 2
  apply Prod.ext
  · simp only [index_bytes, written.out.bytesAt (o' := 598) (l' := 3) (by decide) (.inl (by decide)),
      written.frame 601 (.inl (by decide))]
  · simp only
    apply List.map_congr_left
    intro column member
    have small := List.mem_range.mp member
    have bound : column.toUInt32 < 16 := by rw [UInt32.lt_iff_toNat_lt]; simp; omega
    rw [fors_index _ _ bound, fors_index s _ bound, written.out.bytesAt (by decide) (.inl (by decide))]

theorem select_spec (sk : SecretKey) (message : Bytes) (standard : sk.b = 10)
    (s : Buf) (attempt : UInt32) (value : Nat) (clean : at_ s 646 = 0)
    (candidate : bytesAt s 700 18 = be N value)
    (suffix : bytesAt s 718 114 = sk.P ++ sk.root ++ FRAME ++ message) :
    selected (selectF s attempt) = randomizer sk message (2 ^ 32 - attempt.toNat) value := by
  let hashed := digestAt s 700 132 578
  have frame : Out 578 32 s hashed := hashWork_frame s 1 (src := 700) (len := 132)
    (dst := 578) (count := 32) (by unfold Window; decide) (by unfold Window; decide)
  have clear : at_ hashed 646 = 0 := (frame 646 (by decide) (.inr (by decide))).trans clean
  have kept : bytesAt hashed 700 18 = be N value :=
    (frame.bytesAt (by decide) (.inr (by decide))).trans candidate
  have dig := digest_spec s (be N value) sk.P sk.root message (by
    rw [show 132 = 18 + 114 by rfl, bytesAt_add, candidate, suffix]; simp only [List.append_assoc])
  have limit := attempt.toNat_lt
  have rest : 2 ^ 32 - attempt.toNat = (4294967295 - attempt.toNat) + 1 := by omega
  rw [selectF, rest, randomizer, ← dig, standard]
  change selected (if indexF hashed < 1048576 then _ else _) =
    if (LeanKey.position (indexF hashed).toNat 2).2 < 2 ^ 10 then _ else _
  simp only [← standard_cutoff]
  split
  · rw [accepted _ clear, kept]
  · split
    · rename_i more
      have inc := increment_writes hashed 0 18 value rfl kept
      have next : (attempt + 1).toNat = attempt.toNat + 1 := by
        rw [UInt32.lt_iff_toNat_lt] at more; rw [UInt32.toNat_add]; simp at more ⊢; omega
      have tries : 4294967295 - attempt.toNat = 2 ^ 32 - (attempt + 1).toNat := by omega
      rw [tries]
      apply select_spec sk message standard
      · exact (inc.frame 646 (.inl (by decide))).trans clear
      · exact window_mod inc.bytes
      · rw [inc.out.bytesAt (by decide) (.inr (by decide)), frame.bytesAt (by decide) (.inr (by decide)), suffix]
    · rename_i exhausted
      rw [UInt32.lt_iff_toNat_lt] at exhausted
      simp only [UInt32.reduceToNat] at exhausted
      rw [show 4294967295 - attempt.toNat = 0 by omega, randomizer, selected, store_at _ _ _ (by decide)]
      simp
termination_by 2 ^ 32 - attempt.toNat
decreasing_by omega

theorem randomizer_spec (s : Buf) (sk : SecretKey) (standard : sk.b = 10)
    (clean : at_ s 646 = 0) (pub : bytesAt s 432 18 = sk.P)
    (prf : bytesAt s 450 32 = sk.prf) (root : bytesAt s 482 18 = sk.root) :
    let message := bytesAt s 500 36
    let initial := LeanKey.keccak256 (sk.prf ++ sk.P ++ FRAME ++ message)
    selected (randomizerF s) = randomizer sk message LeanKey.ATTEMPTS (LeanKey.toNat (initial.take N)) := by
  let staged := copy (copy (contextF s) 450 700 32) 432 732 18
  let input := copy (copy staged 536 750 42) 500 792 36
  let hashed := hashAt input 700 128 700
  have prepared := randomizer_input s
  have frame : Out 700 18 input hashed := hashWork_frame input 1 (src := 700) (len := 128)
    (dst := 700) (count := 18) (by unfold Window; decide) (by unfold Window; decide)
  have keep (off len : Nat) (low : 400 ≤ off) (fits : off + len ≤ 700) :
      bytesAt hashed off len = bytesAt (contextF s) off len := by
    rw [frame.bytesAt low (.inl fits), prepared.out.bytesAt low (.inl fits)]
  have tag := context_writes s
  have first := copy_spec hashed 432 718 18 (by decide) (by decide) (by decide)
  have key := first.extend 482 736 18 rfl (by decide) (by decide) (by decide)
  have framed := key.extend 536 754 42 rfl (by decide) (by decide) (by decide)
  have tail := framed.extend 500 796 36 rfl (by decide) (by decide) (by decide)
  simp only [UInt32.reduceToNat] at tail
  have digest : bytesAt hashed 700 18 = (LeanKey.keccak256
      (sk.prf ++ sk.P ++ FRAME ++ bytesAt s 500 36)).take N := by
    rw [← prf, ← pub, ← prepared.bytes]
    exact hashWork_keccak input (src := 700) (len := 128) (dst := 700) (count := 18)
      (by unfold Window; decide) (by unfold Window; decide) (by decide)
  apply select_spec sk (bytesAt s 500 36) standard _ 0
  · rw [tail.frame 646 (.inl (by decide)), frame 646 (by decide) (.inl (by decide)),
      prepared.frame 646 (.inl (by decide)), tag.frame 646 (.inr (by decide)), clean]
  · rw [tail.out.bytesAt (by decide) (.inl (by decide)), ← digest, N, encode_window]
  · rw [tail.bytes, keep 432 18 (by decide) (by decide), keep 482 18 (by decide) (by decide),
      keep 536 42 (by decide) (by decide), keep 500 36 (by decide) (by decide), tag.bytes,
      tag.out.bytesAt (o' := 432) (l' := 18) (by decide) (.inl (by decide)),
      tag.out.bytesAt (o' := 482) (l' := 18) (by decide) (.inl (by decide)),
      tag.out.bytesAt (o' := 500) (l' := 36) (by decide) (.inl (by decide)), pub, root]

theorem select_effect (s : Buf) (attempt : UInt32) (pos : Nat) (low : 400 ≤ pos)
    (digest : pos < 578 ∨ 610 ≤ pos) (scratch : pos < 700 ∨ 718 ≤ pos)
    (output : pos < 23000 ∨ 23018 ≤ pos) :
    at_ (selectF s attempt) pos = at_ s pos ∨ pos = 646 ∧ at_ (selectF s attempt) pos = 1 := by
  let hashed := digestAt s 700 132 578
  have frame : Out 578 32 s hashed := hashWork_frame s 1 (src := 700) (len := 132)
    (dst := 578) (count := 32) (by unfold Window; decide) (by unfold Window; decide)
  rw [← frame pos low digest]
  rw [selectF]
  split
  · exact .inl ((copy_spec hashed 700 23000 18 (by decide) (by decide) (by decide)).frame pos output)
  · split
    · have inc := increment_writes hashed 0 18 _ rfl (encode_window hashed 700 18).symm
      rw [← inc.frame pos scratch]
      exact select_effect (incrementR hashed 0) (attempt + 1) pos low digest scratch output
    · by_cases flag : pos = 646
      · subst pos
        exact .inr ⟨rfl, by rw [store_at _ _ _ (by decide)]; rfl⟩
      exact .inl ((store_writes hashed 646 1 (by decide)).frame pos (by simp; omega))
termination_by (0xffffffff : UInt32).toNat - attempt.toNat
decreasing_by apply put_dec; assumption

theorem select_frame (s : Buf) (attempt : UInt32) (pos : Nat) (low : 400 ≤ pos)
    (digest : pos < 578 ∨ 610 ≤ pos) (flag : pos ≠ 646) (scratch : pos < 700 ∨ 718 ≤ pos)
    (output : pos < 23000 ∨ 23018 ≤ pos) : at_ (selectF s attempt) pos = at_ s pos :=
  (select_effect s attempt pos low digest scratch output).resolve_right (fun changed => flag changed.1)

theorem randomizer_effect (s : Buf) (pos : Nat) (low : 400 ≤ pos)
    (digest : pos < 536 ∨ 610 ≤ pos) (scratch : pos < 700 ∨ 832 ≤ pos)
    (output : pos < 23000 ∨ 23018 ≤ pos) :
    at_ (randomizerF s) pos = at_ s pos ∨ pos = 646 ∧ at_ (randomizerF s) pos = 1 := by
  let staged := copy (copy (contextF s) 450 700 32) 432 732 18
  let input := copy (copy staged 536 750 42) 500 792 36
  let hashed := hashAt input 700 128 700
  have frame : Out 700 18 input hashed := hashWork_frame input 1 (src := 700) (len := 128)
    (dst := 700) (count := 18) (by unfold Window; decide) (by unfold Window; decide)
  have first := copy_spec hashed 432 718 18 (by decide) (by decide) (by decide)
  have key := first.extend 482 736 18 rfl (by decide) (by decide) (by decide)
  have framed := key.extend 536 754 42 rfl (by decide) (by decide) (by decide)
  have tail := framed.extend 500 796 36 rfl (by decide) (by decide) (by decide)
  simp only [UInt32.reduceToNat] at tail
  unfold randomizerF
  rw [← (context_writes s).frame pos (by omega), ← (randomizer_input s).frame pos (by omega),
    ← frame pos low (by omega), ← tail.frame pos (by omega)]
  exact select_effect _ 0 pos low (by omega) (by omega) output

theorem randomizer_frame (s : Buf) (pos : Nat) (low : 400 ≤ pos)
    (digest : pos < 536 ∨ 610 ≤ pos) (flag : pos ≠ 646) (scratch : pos < 700 ∨ 832 ≤ pos)
    (output : pos < 23000 ∨ 23018 ≤ pos) : at_ (randomizerF s) pos = at_ s pos :=
  (randomizer_effect s pos low digest scratch output).resolve_right (fun changed => flag changed.1)

end Spec.Fast
