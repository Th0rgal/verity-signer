import Spec.Fast.Address
import LeanKey.Fors

namespace Spec.Fast

open LeanKey.Fast LeanKey.Keccak
open LeanKey (adrs chunks secrets N A wotsSecrets FORS_PRF)

theorem secret_input (s : Buf) (layer tree kind leaf base : UInt32) :
    bytesAt (copy (address s layer tree kind leaf 0 base) 400 740 32) 700 72 =
      bytesAt s 432 18 ++ adrs layer.toNat tree.toNat kind.toNat leaf.toNat 0 base.toNat ++
        bytesAt s 400 32 := by
  obtain ⟨header, frame⟩ := address_spec s layer tree kind leaf 0 base
  have copied := copy_spec (address s layer tree kind leaf 0 base) 400 740 32
    (by decide) (by decide) (by decide)
  have seed := copied.bytes
  have kept := copied.out
  simp only [UInt32.reduceToNat] at seed kept header
  rw [show 72 = 40 + 32 by rfl, bytesAt_add, kept.bytesAt (by decide) (.inl (by decide)),
    header, show 700 + 40 = 740 by rfl, seed, frame.bytesAt (by decide) (.inl (by decide))]

theorem secret_stream (s : Buf) (layer tree kind leaf base dst count : UInt32)
    (valid : Window dst count) :
    bytesAt (shakeAt (copy (address s layer tree kind leaf 0 base) 400 740 32)
      700 72 dst count) dst.toNat count.toNat =
    LeanKey.shake256 (bytesAt s 432 18 ++
      adrs layer.toNat tree.toNat kind.toNat leaf.toNat 0 base.toNat ++ bytesAt s 400 32)
      count.toNat := by
  rw [shakeAt_spec _ (by unfold Window; decide) valid]
  simp only [UInt32.reduceToNat, secret_input, LeanKey.shake256]

theorem wots_secrets (s : Buf) (layer tree leaf : UInt32) :
    chunks (bytesAt (shakeAt (copy (address s layer tree 5 leaf 0 0) 400 740 32)
      700 72 3240 648) 3240 648) N =
    wotsSecrets (bytesAt s 432 18) (bytesAt s 400 32) layer.toNat tree.toNat leaf.toNat := by
  exact congrArg (fun data => chunks data N)
    (secret_stream s layer tree 5 leaf 0 3240 648 (by unfold Window; decide))

theorem fors_secrets (s : Buf) (tree leaf column : UInt32) (bounded : column < 16) :
    chunks (bytesAt (shakeAt (copy (address s 0 tree 6 leaf 0 (column * 1024)) 400 740 32)
      700 72 4096 18432) 4096 18432) N =
    secrets (bytesAt s 432 18) (bytesAt s 400 32) (2 ^ A)
      (adrs 0 tree.toNat FORS_PRF leaf.toNat 0 (column.toNat * 2 ^ A)) := by
  have result := secret_stream s 0 tree 6 leaf (column * 1024) 4096 18432 (by unfold Window; decide)
  have offset : (column * 1024).toNat = column.toNat * 2 ^ A := by
    rw [UInt32.toNat_mul, Nat.mod_eq_of_lt]
    · rfl
    · have small := UInt32.lt_iff_toNat_lt.mp bounded
      simp only [UInt32.reduceToNat] at small ⊢
      omega
  rw [offset] at result
  exact congrArg (fun data => chunks data N) result

end Spec.Fast
