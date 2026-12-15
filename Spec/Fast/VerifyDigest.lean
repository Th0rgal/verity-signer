import LeanKey.Fast.VerifyDigest
import Spec.Fast.Verify
import Spec.Fast.VerifyFors
import LeanKey.Fast.VerifyFull
import Spec.Fast.VerifyLayers

namespace Spec.Fast

open LeanKey.Fast

theorem stageVerifyDigest_writes (s : Buf) :
    Writes (contextF s) (stageVerifyDigest s) 700 132
      (bytesAt s 23000 18 ++ bytesAt s 432 18 ++ bytesAt s 482 18 ++ LeanKey.FRAME ++ bytesAt s 500 36) := by
  have first := copy_spec (contextF s) 23000 700 18 (by decide) (by decide) (by decide)
  have seed := first.extend 432 718 18 rfl (by decide) (by decide) (by decide)
  have root := seed.extend 482 736 18 rfl (by decide) (by decide) (by decide)
  have framed := root.extend 536 754 42 rfl (by decide) (by decide) (by decide)
  have result := framed.extend 500 796 36 rfl (by decide) (by decide) (by decide)
  have frame := context_writes s
  simp only [UInt32.reduceToNat, frame.bytes] at result
  rw [frame.out.bytesAt (o' := 23000) (l' := 18) (by decide) (.inr (by decide)),
    frame.out.bytesAt (o' := 432) (l' := 18) (by decide) (.inl (by decide)),
    frame.out.bytesAt (o' := 482) (l' := 18) (by decide) (.inl (by decide)),
    frame.out.bytesAt (o' := 500) (l' := 36) (by decide) (.inl (by decide))] at result
  exact result

theorem verifyDigest_frame (s : Buf) (pos : Nat) (low : 400 ≤ pos)
    (outside : pos < 536 ∨ 610 ≤ pos) (scratch : pos < 700 ∨ 832 ≤ pos) :
    at_ (verifyDigestF s) pos = at_ s pos := by
  have hashed : Out 578 32 (stageVerifyDigest s) (verifyDigestF s) :=
    hashWork_frame _ 1 (src := 700) (len := 132) (dst := 578) (count := 32)
      (by unfold Window; decide) (by unfold Window; decide)
  rw [hashed pos low (by omega), (stageVerifyDigest_writes s).frame pos scratch,
    (context_writes s).frame pos (by omega)]

def readVerifyDigest (s : Buf) : Nat × List Nat :=
  ((indexF s).toNat, (List.range 16).map fun column => (forsIndex s column.toUInt32).toNat)

theorem verifyDigest_exact (s : Buf) :
    readVerifyDigest (verifyDigestF s) = LeanKey.digest (bytesAt s 23000 18)
      (bytesAt s 432 18) (bytesAt s 482 18) (bytesAt s 500 36) :=
  digest_spec _ _ _ _ _ (stageVerifyDigest_writes s).bytes

def verifyFromDigest (s : Buf) : Bool :=
  let index := indexF s
  let mid := verifyForsF s (index >>> 5) (index &&& 31)
  verifyLayers (bytesAt mid 432 18) (bytesAt mid 482 18) index.toNat (bytesAt mid 610 18)
    (bytesAt mid 26186 742) (bytesAt mid 26928 742) (bytesAt mid 27670 976)

theorem verifyFromDigest_exact (s : Buf) :
    verifyFromDigest s = verifyAfterDigest (bytesAt s 432 18) (bytesAt s 482 18) s (readVerifyDigest s) := by
  let mid := verifyForsF s (indexF s >>> 5) (indexF s &&& 31)
  obtain ⟨root, frame⟩ := verifyFors_exact s (indexF s >>> 5) (indexF s &&& 31)
  have preserved (off len : Nat) (low : 400 ≤ off) (safe : off + len ≤ 610 ∨ 22816 ≤ off) :
      bytesAt mid off len = bytesAt s off len := by
    apply bytesAt_congr
    intro pos lo hi
    exact frame pos (by omega) (by omega) (by omega) (by omega) (by omega)
  have picks : ((List.range 16).map fun column => (forsIndex s column.toUInt32).toNat) =
      (List.range 16).map (selection (bytesAt s 578 20)) := by
    apply List.map_congr_left
    intro column member
    have small := List.mem_range.mp member
    have limit : column.toUInt32 < 16 := by rw [UInt32.lt_iff_toNat_lt]; simp; omega
    rw [fors_index _ _ limit, show column.toUInt32.toNat = column by simp; omega]; rfl
  simp only [verifyFromDigest, verifyAfterDigest, readVerifyDigest, picks,
    (layer_positions (indexF s) (index_bound s)).1, root, mid] at *
  rw [preserved 432 18 (by decide) (by decide), preserved 482 18 (by decide) (by decide),
    preserved 26186 742 (by decide) (by decide), preserved 26928 742 (by decide) (by decide),
    preserved 27670 976 (by decide) (by decide)]

theorem verifyFull_staged (s : Buf) (clean : at_ s 646 = 0) :
    verifyFullF s = verifyFromDigest (verifyDigestF s) := by
  rw [verifyFullF, flag_read, ite_eq_right (fun bad => bad clean)]
  have flag := (verifyDigest_frame s 646 (by decide) (.inr (by decide)) (.inl (by decide))).trans clean
  generalize verifyDigestF s = hashed at flag ⊢
  let index := indexF hashed
  have frame := (verifyFors_exact hashed (index >>> 5) (index &&& 31)).2
  exact verifyLayers_exact _ index (index_bound hashed)
    ((frame 646 (by decide) (.inr (by decide)) (.inl (by decide)) (.inl (by decide)) (.inl (by decide))).trans flag)

def checkDigestReply (wire : LeanKey.Bytes) (s : Buf) : Bool :=
  if wire = bytesAt s 23000 5646 then verifyFullF s else false

theorem verifyAfterDigest_frame (s hashed : Buf) (decoded : Nat × List Nat)
    (frame : ∀ pos, 400 ≤ pos → (pos < 536 ∨ 610 ≤ pos) → (pos < 700 ∨ 832 ≤ pos) →
      at_ hashed pos = at_ s pos) :
    verifyAfterDigest (bytesAt hashed 432 18) (bytesAt hashed 482 18)
      hashed decoded = verifyAfterDigest (bytesAt s 432 18) (bytesAt s 482 18) s decoded := by
  have preserved (off len : Nat) (low : 400 ≤ off) (safe : off + len ≤ 536 ∨ 832 ≤ off) :
      bytesAt hashed off len = bytesAt s off len := by
    apply bytesAt_congr
    intro pos lo hi
    exact frame pos (by omega) (by omega) (by omega)
  simp only [verifyAfterDigest, preserved 432 18 (by decide) (by decide),
    preserved 482 18 (by decide) (by decide), preserved 23018 3168 (by decide) (by decide),
    preserved 26186 742 (by decide) (by decide), preserved 26928 742 (by decide) (by decide),
    preserved 27670 976 (by decide) (by decide)]

theorem verifyFull_exact (s : Buf) :
    verifyFullF s = if at_ s 646 = 0 then LeanKey.verify (bytesAt s 432 18 ++ bytesAt s 482 18)
      (bytesAt s 500 36) (bytesAt s 23000 5646) else false := by
  by_cases clean : at_ s 646 = 0
  · rw [ite_eq_left clean, verifyFull_staged s clean, ← verifyRegions_exact]
    simp only [verifyRegions, List.length_append, bytesAt_length,
    show 18 + 18 = 36 by rfl, ne_eq, not_true_eq_false, or_self, ite_false, LeanKey.N,
    List.take_left' (bytesAt_length s 432 18), List.drop_left' (bytesAt_length s 432 18),
    verifyFromDigest_exact, verifyAfterDigest_frame s _ _ (verifyDigest_frame s), verifyDigest_exact]
  · rw [verifyFullF, flag_read, ite_eq_left clean, ite_eq_right clean]

theorem checkDigestReply_exact (wire : LeanKey.Bytes) (s : Buf) :
    checkDigestReply wire s = checkReply (bytesAt s 432 18 ++ bytesAt s 482 18) (bytesAt s 500 36) wire s := by
  rw [checkDigestReply, verifyFull_exact, checkReply, replySize, flag_read, verifyRegions_exact]
  by_cases clean : at_ s 646 = 0 <;> simp [clean]

theorem checkDigestFixed_iff (request candidate : Buf) (scratch : PublicBuf) (wire : LeanKey.Bytes) :
    checkDigestReply wire (prepareFixed candidate (capturePublic request scratch)) = true ↔
      matchPublic candidate (publicSnapshot request) 0 = true ∧ signedBytes candidate = some wire ∧
      LeanKey.verify (bytesAt request 432 18 ++ bytesAt request 482 18) (bytesAt request 500 36) wire = true := by
  rw [prepareFixed_exact, checkDigestReply_exact]
  exact prepareBound_check request candidate wire

end Spec.Fast
