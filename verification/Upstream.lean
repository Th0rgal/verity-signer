import Scheme.Spec
import Spec.Fast.Sponge
import Spec.Fast.Address

set_option autoImplicit false

namespace LeanKey.Upstream

open LeanKey.Fast LeanKey.Keccak _root_.Spec.Fast

theorem address_bytes_upstream (arena : Buf) (layer tree kind leaf word2 word3 : UInt32) :
    bytesAt (address arena layer tree kind leaf word2 word3) 718 22 =
      leanSphincs.Spec.adrs layer.toNat tree.toNat kind.toNat leaf.toNat word2.toNat word3.toNat :=
  address_bytes arena layer tree kind leaf word2 word3

theorem permute_upstream (arena : Buf) :
    view (permute arena) = leanSphincs.Keccak.keccakF1600 (view arena) :=
  permute_view arena

theorem absorb_eq (first : UInt8) (blocks : Nat) (state : KeccakState) (data : List UInt8) :
    absorb first blocks state data =
      leanSphincs.Keccak.absorbWith (m := Id) leanSphincs.Keccak.keccakF1600 first blocks state data := by
  induction blocks generalizing state data with
  | zero => rfl
  | succ blocks previous =>
    rw [absorb, previous]
    rfl

theorem keccak_eq (data : List UInt8) : Keccak.keccak256 data = leanSphincs.Keccak.keccak256 data := by
  unfold Keccak.keccak256
  rw [absorb_eq]
  rfl

theorem sponge_upstream (src dst : Region) (arena : Buf) (size : dst.len.toNat = 32) :
    msgL (sponge padFirst src dst arena) dst =
      leanSphincs.Keccak.digestBytes (leanSphincs.Keccak.keccak256 (msgL arena src)) := by
  rw [sponge_keccak256 src dst arena size, keccak_eq]
  rfl

end LeanKey.Upstream

#print axioms LeanKey.Upstream.address_bytes_upstream
#print axioms LeanKey.Upstream.permute_upstream
#print axioms LeanKey.Upstream.sponge_upstream
