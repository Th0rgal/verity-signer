import Spec.Fast.Index
import Spec.Fast.Inputs

namespace Spec.Fast

open LeanKey.Fast LeanKey.Keccak
open LeanKey (Bytes digits be adrs ENCODING)

def nibble (s : Buf) (index : Nat) : Nat :=
  LeanKey.toNat (bytesAt s 3100 32) / 2 ^ (256 - 4 * (index + 1)) % 16

theorem nibble_pair (s : Buf) (pos : Nat) (small : pos < 18) :
    let byte := (at_ s (3100 + pos)).toNat
    nibble s (2 * pos) = byte / 16 ∧ nibble s (2 * pos + 1) = byte % 16 := by
  let rest := 31 - pos
  have size : 32 = pos + 1 + rest := by unfold rest; omega
  have top : 256 - 4 * (2 * pos + 1) = 8 * rest + 4 := by unfold rest; omega
  have bottom : 256 - 4 * (2 * pos + 1 + 1) = 8 * rest := by unfold rest; omega
  have drop := discard_suffix (bytesAt s 3100 (pos + 1)) (bytesAt s (3100 + (pos + 1)) rest)
  rw [bytesAt_length] at drop
  have last : bytesAt s (3100 + pos) 1 = [at_ s (3100 + pos)] := rfl
  have bound := (at_ s (3100 + pos)).toNat_lt
  simp only [nibble, size, bytesAt_add s 3100 (pos + 1) rest, top, bottom, Nat.pow_add,
    Nat.pow_mul, show 2 ^ 8 = 256 by rfl, ← Nat.div_div_eq_div_mul, drop]
  simp only [bytesAt_add s 3100 pos 1, last, LeanKey.toNat, List.foldl_append, List.foldl_cons, List.foldl_nil]
  constructor <;> omega

theorem digit_sum_loop (s : Buf) (pos total : UInt32) (bounded : pos.toNat ≤ 18)
    (room : total.toNat ≤ 30 * pos.toNat)
    (sum : total.toNat = ((List.range (2 * pos.toNat)).map (nibble s)).sum) :
    (digitSum s pos total).toNat = ((List.range 36).map (nibble s)).sum := by
  rw [digitSum]
  split
  · rename_i more
    have small : pos.toNat < 18 := UInt32.lt_iff_toNat_lt.mp more
    have inc : (pos + 1).toNat = pos.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
    have addr : (3100 + pos).toNat = 3100 + pos.toNat := by rw [UInt32.toNat_add]; simp; omega
    let byte := (load s (3100 + pos)).toUInt32
    have read : byte.toNat = (at_ s (3100 + pos.toNat)).toNat := by
      rw [UInt8.toNat_toUInt32, load_at _ _ (by unfold arena; omega), addr]
    have bound := (at_ s (3100 + pos.toNat)).toNat_lt
    have step : (total + (byte >>> 4) + (byte &&& 15)).toNat =
        total.toNat + nibble s (2 * pos.toNat) + nibble s (2 * pos.toNat + 1) := by
      obtain ⟨high, low⟩ := nibble_pair s _ small
      rw [UInt32.toNat_add, UInt32.toNat_add, low_bits byte 4 15 rfl, UInt32.toNat_shiftRight,
        Nat.shiftRight_eq_div_pow, read, high, low]
      rw [show (4 : UInt32).toNat % 32 = 4 by rfl]; omega
    apply digit_sum_loop s _ _ (by omega)
    · rw [step, inc, (nibble_pair s _ small).1, (nibble_pair s _ small).2]; omega
    · rw [step, inc, show 2 * (pos.toNat + 1) = 2 * pos.toNat + 1 + 1 by omega,
        List.range_succ, List.range_succ, List.map_append, List.map_append, List.sum_append,
        List.sum_append, sum]; simp
  · rename_i stop
    rw [UInt32.lt_iff_toNat_lt] at stop
    simp only [UInt32.reduceToNat] at stop
    rw [show 2 * pos.toNat = 36 by omega] at sum
    exact sum
termination_by 18 - pos.toNat
decreasing_by omega

theorem digit_sum (s : Buf) :
    (digitSum s 0 0).toNat = ((List.range 36).map (nibble s)).sum :=
  digit_sum_loop s 0 0 (by decide) (by decide) rfl

theorem counter_digits (s : Buf) (layer tree leaf counter : UInt32) (pub message : Bytes)
    (input : bytesAt s 700 58 = pub ++ adrs layer.toNat tree.toNat ENCODING leaf.toNat ++ message) :
    let hashed := digestAt (put32 s 758 counter) 700 62 3100
    (List.range 36).map (nibble hashed) =
      digits pub layer.toNat tree.toNat leaf.toNat message (be 4 counter.toNat) := by
  have encoded := put32_writes s 758 counter (by decide)
  simp only [UInt32.reduceToNat] at encoded
  have full : bytesAt (put32 s 758 counter) 700 62 = pub ++
      adrs layer.toNat tree.toNat ENCODING leaf.toNat ++ message ++ be 4 counter.toNat := by
    rw [show 62 = 58 + 4 by rfl, bytesAt_add, encoded.out.bytesAt (by decide) (.inl (by decide)),
      input, show 700 + 58 = 758 by rfl, encoded.bytes]
  have hash := hashWork_keccak (put32 s 758 counter) (src := 700) (len := 62) (dst := 3100)
    (count := 32) (by unfold Window; decide) (by unfold Window; decide) (by decide)
  simp only [UInt32.reduceToNat, List.take_of_length_le (Nat.le_of_eq
    (LeanKey.Spec.digestBytes_length _)), full] at hash
  simp only [digestAt, digits, LeanKey.keccak256, LeanKey.V]
  apply List.map_congr_left
  intro index _
  rw [nibble, hash]

def CounterFrame (s hashed : Buf) : Prop :=
  ∀ pos, 400 ≤ pos → (pos < 758 ∨ 762 ≤ pos) → (pos < 3100 ∨ 3132 ≤ pos) →
    at_ hashed pos = at_ s pos

inductive CounterResult (s result : Buf) (layer tree leaf dst : UInt32) :
    Option (Nat × List Nat) → Prop where
  | exhausted (flag : at_ result 646 = 1) : CounterResult s result layer tree leaf dst none
  | found (hashed : Buf) (counter : UInt32) (frame : CounterFrame s hashed)
      (done : result = copy (put32 (wotsValues hashed layer tree leaf true) 3236 counter) 3236 dst 652) :
      CounterResult s result layer tree leaf dst (some (counter.toNat, (List.range 36).map (nibble hashed)))

private theorem counter_step (s : Buf) (layer tree leaf counter : UInt32) (pub message : Bytes)
    (input : bytesAt s 700 58 = pub ++ adrs layer.toNat tree.toNat ENCODING leaf.toNat ++ message) :
    let hashed := digestAt (put32 s 758 counter) 700 62 3100
    LeanKey.wotsCounter pub layer.toNat tree.toNat leaf.toNat message (2 ^ 32 - counter.toNat) counter.toNat =
      if digitSum hashed 0 0 = 340 then some (counter.toNat, (List.range 36).map (nibble hashed))
      else LeanKey.wotsCounter pub layer.toNat tree.toNat leaf.toNat message
        (4294967295 - counter.toNat) (counter.toNat + 1) := by
  have limit := counter.toNat_lt
  have rest : 2 ^ 32 - counter.toNat = (4294967295 - counter.toNat) + 1 := by omega
  dsimp only
  rw [rest, LeanKey.wotsCounter, ← counter_digits s _ _ _ counter _ _ input]
  simp only [← digit_sum, ← UInt32.toNat_inj, LeanKey.T, UInt32.reduceToNat]

private theorem CounterResult.prepend {s mid result layer tree leaf dst outcome}
    (frame : CounterFrame s mid) (later : CounterResult mid result layer tree leaf dst outcome) :
    CounterResult s result layer tree leaf dst outcome := by
  cases later with
  | exhausted flag => exact .exhausted flag
  | found last chosen preserved done =>
    exact .found last chosen (fun pos low word hash => (preserved pos low word hash).trans
      (frame pos low word hash)) done

theorem try_counter_spec (s : Buf) (layer tree leaf dst counter : UInt32) (pub message : Bytes)
    (input : bytesAt s 700 58 = pub ++ adrs layer.toNat tree.toNat ENCODING leaf.toNat ++ message) :
    CounterResult s (tryCounter s layer tree leaf dst counter) layer tree leaf dst
      (LeanKey.wotsCounter pub layer.toNat tree.toNat leaf.toNat message
        (2 ^ 32 - counter.toNat) counter.toNat) := by
  let hashed := digestAt (put32 s 758 counter) 700 62 3100
  have frame : CounterFrame s hashed := by
    have out : Out 3100 32 (put32 s 758 counter) hashed := hashWork_frame _ 1
      (src := 700) (len := 62) (dst := 3100) (count := 32) (by unfold Window; decide) (by unfold Window; decide)
    intro pos low word hash
    exact (out pos low hash).trans ((put32_writes s 758 counter (by decide)).frame pos word)
  have kept : bytesAt hashed 700 58 = pub ++ adrs layer.toNat tree.toNat ENCODING leaf.toNat ++ message :=
    (bytesAt_congr (s := s) (fun pos low high => frame pos (by omega) (.inl high) (.inl (by omega)))).trans input
  have limit := counter.toNat_lt
  rw [tryCounter, counter_step s _ _ _ counter _ _ input]
  split
  · exact .found hashed counter frame rfl
  · split
    · rename_i more
      have inc : (counter + 1).toNat = counter.toNat + 1 := by
        rw [UInt32.lt_iff_toNat_lt] at more; rw [UInt32.toNat_add]; simp at more ⊢; omega
      rw [← inc, show 4294967295 - counter.toNat = 2 ^ 32 - (counter + 1).toNat by omega]
      exact CounterResult.prepend frame (try_counter_spec hashed layer tree leaf dst (counter + 1) pub message kept)
    · rename_i exhausted
      rw [UInt32.lt_iff_toNat_lt] at exhausted
      simp only [UInt32.reduceToNat] at exhausted
      rw [show 4294967295 - counter.toNat = 0 by omega, LeanKey.wotsCounter]
      exact .exhausted (by rw [store_at _ _ _ (by decide), ite_eq_left (by decide)])
termination_by 2 ^ 32 - counter.toNat
decreasing_by omega

theorem wots_counter_spec (s : Buf) (layer tree leaf dst : UInt32) :
    let staged := copy (address s layer tree 7 leaf 0 0) 610 740 18
    CounterResult staged (wotsSignF s layer tree leaf dst) layer tree leaf dst
      (LeanKey.wotsCounter (bytesAt s 432 18) layer.toNat tree.toNat leaf.toNat
        (bytesAt s 610 18) LeanKey.ATTEMPTS 0) := by
  have header := address_writes s layer tree 7 leaf 0 0
  have full := header.extend 610 740 18 rfl (by decide) (by decide) (by decide)
  exact try_counter_spec _ layer tree leaf dst 0 (bytesAt s 432 18) (bytesAt s 610 18) full.bytes

theorem chain_digit (s : Buf) (index : UInt32) (bound : index < 36) :
    let byte := (load s (3100 + index / 2)).toUInt32
    (if index % 2 = 0 then byte >>> 4 else byte &&& 15).toNat =
      ((List.range 36).map (nibble s)).getD index.toNat 0 := by
  have small : index.toNat < 36 := UInt32.lt_iff_toNat_lt.mp bound
  have addr : (3100 + index / 2).toNat = 3100 + index.toNat / 2 := by
    rw [UInt32.toNat_add, UInt32.toNat_div]; simp; omega
  have read : load s (3100 + index / 2) = at_ s (3100 + index.toNat / 2) := by
    rw [load_at _ _ (by unfold arena; omega), addr]
  have get : ((List.range 36).map (nibble s)).getD index.toNat 0 = nibble s index.toNat := by
    simp [List.getD_eq_getElem?_getD, small]
  obtain ⟨high, low⟩ := nibble_pair s (index.toNat / 2) (by omega)
  dsimp only
  rw [get, read]
  split
  · rename_i even
    rw [← UInt32.toNat_inj, UInt32.toNat_mod] at even
    simp only [UInt32.reduceToNat] at even
    rw [show 2 * (index.toNat / 2) = index.toNat by omega] at high
    rw [UInt32.toNat_shiftRight, UInt8.toNat_toUInt32, Nat.shiftRight_eq_div_pow, high]; rfl
  · rename_i odd
    rw [← UInt32.toNat_inj, UInt32.toNat_mod] at odd
    simp only [UInt32.reduceToNat] at odd
    rw [show 2 * (index.toNat / 2) + 1 = index.toNat by omega] at low
    rw [low_bits _ 4 15 rfl, UInt8.toNat_toUInt32, low]

end Spec.Fast
