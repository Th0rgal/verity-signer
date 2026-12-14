import LeanKey.Fast.VerifyDigest
import Spec.Fast.Verify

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

def checkDigestReply (wire : LeanKey.Bytes) (s : Buf) : Bool :=
  if replySize s = 5646 ∧ wire = bytesAt s 23000 5646 then
    let hashed := verifyDigestF s
    verifyAfterDigest (bytesAt hashed 432 18) (bytesAt hashed 482 18) hashed (readVerifyDigest hashed)
  else false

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

theorem checkDigestReply_exact (wire : LeanKey.Bytes) (s : Buf) :
    checkDigestReply wire s = checkReply (bytesAt s 432 18 ++ bytesAt s 482 18) (bytesAt s 500 36) wire s := by
  simp only [checkDigestReply, checkReply, verifyRegions, List.length_append, bytesAt_length,
    show 18 + 18 = 36 by rfl, ne_eq, not_true_eq_false, or_self, ite_false, LeanKey.N,
    List.take_left' (bytesAt_length s 432 18), List.drop_left' (bytesAt_length s 432 18),
    verifyAfterDigest_frame s _ _ (verifyDigest_frame s), verifyDigest_exact]

theorem checkDigestFixed_iff (request candidate : Buf) (scratch : PublicBuf) (wire : LeanKey.Bytes) :
    checkDigestReply wire (prepareFixed candidate (capturePublic request scratch)) = true ↔
      matchPublic candidate (publicSnapshot request) 0 = true ∧ signedBytes candidate = some wire ∧
      LeanKey.verify (bytesAt request 432 18 ++ bytesAt request 482 18) (bytesAt request 500 36) wire = true := by
  rw [prepareFixed_exact, checkDigestReply_exact]
  exact prepareBound_check request candidate wire

end Spec.Fast
