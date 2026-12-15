import Spec.Fast.Digits
import LeanKey.Fast.VerifyWots

namespace Spec.Fast

open LeanKey.Fast

theorem verifyDigits_exact (s : Buf) (layer tree leaf src : UInt32)
    (low : 26186 ≤ src.toNat) (high : src.toNat + 652 ≤ 28646) :
    let hashed := verifyDigitsF s layer tree leaf src
    (List.range 36).map (nibble hashed) = LeanKey.digits (bytesAt s 432 18)
      layer.toNat tree.toNat leaf.toNat (bytesAt s 610 18) (bytesAt s src.toNat 4) ∧
    ∀ pos, 400 ≤ pos → (pos < 700 ∨ 762 ≤ pos) → (pos < 3100 ∨ 3132 ≤ pos) →
      at_ hashed pos = at_ s pos := by
  let staged := copy (address s layer tree 7 leaf 0 0) 610 740 18
  let ready := copy staged src 758 4
  have header := address_writes s layer tree 7 leaf 0 0
  have message := header.extend 610 740 18 rfl (by decide) (by decide) (by decide)
  have counter := copy_spec staged src 758 4 (by unfold arena; simp; omega)
    (by decide) (.inr (by simp; omega))
  simp only [UInt32.reduceToNat] at message counter
  rw [message.out.bytesAt (by omega) (.inr (by omega))] at counter
  have full := message.append counter rfl
  have input : Window 700 62 := by unfold Window; decide
  have output : Window 3100 32 := by unfold Window; decide
  constructor
  · have hash := hashWork_keccak ready input output (by decide)
    simp only [UInt32.reduceToNat, List.take_of_length_le (Nat.le_of_eq
      (LeanKey.Spec.digestBytes_length _))] at hash
    simp only [verifyDigitsF, digestAt, LeanKey.digits, LeanKey.keccak256, LeanKey.V]
    apply List.map_congr_left
    intro index _
    rw [nibble, hash, show 62 = 40 + 18 + 4 by rfl, full.bytes]
    rfl
  · intro pos min scratch dest
    exact (hashWork_frame ready 1 input output pos min dest).trans (full.frame pos scratch)

end Spec.Fast
