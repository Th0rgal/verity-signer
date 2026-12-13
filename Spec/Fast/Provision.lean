import LeanKey.Fast.Provision
import Spec.Fast.Sign

namespace Spec.Fast

open LeanKey.Fast

/-- Provisioning produces the reference key fields and packed standard tree. -/
theorem provision_spec (s : Buf) :
    KeyLayout (provisionF s) (LeanKey.keygen (bytesAt s 400 32) 10).2 :=
  (keygen_spec s).1

/-- For any valid restored image, the optional signature agrees with the
    reference signer on the current request, for every initial status byte. -/
theorem signProvisioned_spec (s : Buf) (sk : LeanKey.SecretKey)
    (layout : KeyLayout s sk) (standard : sk.b = 10) :
    signedBytes (signProvisionedF s) = LeanKey.sign sk (bytesAt s 500 36) := by
  let ready := store s 646 0
  have read (pos : Nat) (apart : 646 ≠ pos) : at_ ready pos = at_ s pos := by
    simp [ready, store_at s 646 0 (by decide), apart]
  have keep (off len : Nat) (apart : off + len ≤ 646 ∨ 646 < off) :
      bytesAt ready off len = bytesAt s off len :=
    bytesAt_congr fun pos lo hi => read pos (by omega)
  have valid : KeyLayout ready sk :=
    ⟨(keep 400 32 (by decide)).trans layout.seed,
     (keep 432 18 (by decide)).trans layout.pub,
     (keep 450 32 (by decide)).trans layout.prf,
     (keep 482 18 (by decide)).trans layout.root,
     (keep 3900 144 (by decide)).trans layout.nodes,
     layout.kept.transfer fun pos lo _ => read pos (by omega)⟩
  have clean : at_ ready 646 = 0 := by simp [ready, store_at s 646 0 (by decide)]
  exact (sign_spec ready sk valid standard clean).trans
    (congrArg (LeanKey.sign sk) (keep 500 36 (by decide)))

theorem provisionDigest_spec (s : Buf) :
    bytesAt (provisionDigestF s) 65494 32 =
      LeanKey.keccak256 ((bytesAt s 400 100 ++ bytesAt s 3900 144) ++ bytesAt s 28648 36846) := by
  let staged := copy (copy s 400 28404 100) 3900 28504 144
  have staging := (copy_spec s 400 28404 100 (by decide) (by decide) (by decide)).extend
    3900 28504 144 (by decide) (by decide) (by decide) (by decide)
  have input : bytesAt staged 28404 37090 =
      (bytesAt s 400 100 ++ bytesAt s 3900 144) ++ bytesAt s 28648 36846 := by
    rw [show 37090 = 244 + 36846 by rfl, bytesAt_add]
    apply congr (f₁ := List.append (bytesAt staged 28404 244))
    · exact congrArg List.append staging.bytes
    · exact staging.out.bytesAt (by decide) (.inr (by decide))
  have hashed := hashWork_keccak staged (src := 28404) (len := 37090) (dst := 65494) (count := 32)
    (by unfold Window; decide) (by unfold Window; decide) (by decide)
  have kept : bytesAt (provisionDigestF s) 65494 32 =
      bytesAt (digestAt staged 28404 37090 65494) 65494 32 := by
    apply bytesAt_congr
    intro pos lo hi
    simp [provisionDigestF, staged, wipeLoop_at _ 28404 28648 (by decide), show ¬pos < 28648 by omega]
  rw [kept, ← input]
  simpa only [digestAt, LeanKey.keccak256, UInt32.reduceToNat,
    List.take_of_length_le (Nat.le_of_eq (LeanKey.Spec.digestBytes_length _))] using hashed

namespace Journal

theorem completeProvisioned_spec (s : Buf) (length pressed : UInt32) (before after : Slots)
    (sk : LeanKey.SecretKey) (layout : KeyLayout s sk) (standard : sk.b = 10) :
    signedBytes (completeProvisionedDemo s length pressed before.1 before.2 after.1 after.2) =
      if enters s length pressed before after then LeanKey.sign sk (bytesAt s 500 36) else none := by
  simp only [completeProvisionedDemo, enters, ack]
  split <;> rename_i gate
  · rw [checked_reply, signProvisioned_spec s sk layout standard]
    simp [gate]
  · rw [signedBytes, refuse_at _ _ (by decide)]
    simp [gate]

end Journal
end Spec.Fast
