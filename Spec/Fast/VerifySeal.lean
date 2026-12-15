import LeanKey.Fast.VerifySeal
import Spec.Fast.VerifyDigest

namespace Spec.Fast

open LeanKey.Fast

theorem arena_ext (left right : Buf) (same : ∀ pos, pos < arena → at_ left pos = at_ right pos) :
    left = right := by
  have equal : left.data = right.data := by
    apply ByteArray.ext
    have size : left.data.data.size = arena := left.size_eq
    apply Array.ext (size.trans right.size_eq.symm)
    intro pos low high
    have value := same pos (by rwa [← size])
    simp only [at_, Array.getD, dite_eq_left low, dite_eq_left high] at value
    exact value
  cases left; cases right; cases equal; rfl

theorem verifyArena_frame (s : Buf) (pos : Nat) (low : 23000 ≤ pos) :
    at_ (verifyArenaF s) pos = at_ s pos := by
  let hashed := verifyDigestF s
  let index := indexF hashed
  let mid := verifyForsF hashed (index >>> 5) (index &&& 31)
  let first := verifyLayerF mid 0 (index >>> 5) (index &&& 31) 26186 5
  let second := verifyLayerF first 1 ((index >>> 5) >>> 5) ((index >>> 5) &&& 31) 26928 5
  obtain ⟨bottom, middle, top⟩ := layer_positions index (index_bound hashed)
  have keep {before after : Buf} (frame : LayerFrame before after) : at_ after pos = at_ before pos :=
    frame pos (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  apply Eq.trans (keep (verifyLayer_exact second index 2 0 (index >>> 10) 27670 18
    top (by decide) (by decide) (by decide)).2)
  apply Eq.trans (keep (verifyLayer_exact first index 1 ((index >>> 5) >>> 5) ((index >>> 5) &&& 31)
    26928 5 middle (by decide) (by decide) (by decide)).2)
  apply Eq.trans (keep (verifyLayer_exact mid index 0 (index >>> 5) (index &&& 31) 26186 5
    bottom (by decide) (by decide) (by decide)).2)
  exact ((verifyFors_exact hashed (index >>> 5) (index &&& 31)).2 pos (by omega) (by omega)
    (by omega) (by omega) (by omega)).trans (verifyDigest_frame s pos (by omega) (by omega) (by omega))

theorem seal_after_verify (s last : Buf) (clean : at_ s 646 = 0)
    (frame : ∀ pos, 23000 ≤ pos → at_ last pos = at_ s pos) :
    (if acceptsRoot last then sealReply last else refuseDemo last) =
    (if acceptsRoot last then sealReply s else refuseDemo s) := by
  split
  · rename_i valid
    have good : at_ last 646 = 0 := by
      rw [acceptsRoot, flag_read] at valid
      split at valid
      · assumption
      · contradiction
    apply arena_ext
    intro pos inside
    rw [sealReply_at _ _ inside, sealReply_at _ _ inside, clean, good]
    split
    · rename_i region
      exact frame pos region.2.1
    · rfl
  · exact arena_ext _ _ fun pos inside => (refuse_at last pos inside).trans (refuse_at s pos inside).symm

theorem verifySeal_exact (s : Buf) :
    verifySealF s = if verifyFullF s then sealReply s else refuseDemo s := by
  rw [verifySealF, verifyFullF, flag_read]
  split
  · rfl
  · rename_i clean
    exact seal_after_verify s (verifyArenaF s) (Decidable.not_not.mp clean) (verifyArena_frame s)

end Spec.Fast
