import Spec.Fast.Sign

namespace Spec.Fast

open LeanKey.Fast
open LeanKey (Bytes digest position forsPkFromSig verifyLayer)

def verifyRegions (pk message : Bytes) (s : Buf) : Bool :=
  if pk.length ≠ 36 ∨ message.length ≠ 36 then false else
    let seed := pk.take LeanKey.N
    let root := pk.drop LeanKey.N
    let (index, indices) := digest (bytesAt s 23000 18) seed root message
    let (tree, leaf) := position index 0
    let fors := forsPkFromSig seed tree leaf indices (bytesAt s 23018 3168)
    match verifyLayer seed index 0 fors (bytesAt s 26186 742) with
    | none => false
    | some first =>
      match verifyLayer seed index 1 first (bytesAt s 26928 742) with
      | none => false
      | some second =>
        match verifyLayer seed index 2 second (bytesAt s 27670 976) with
        | none => false
        | some reached => decide (reached = root)

private theorem takeRegion (s : Buf) (off count rest : Nat) :
    (bytesAt s off (count + rest)).take count = bytesAt s off count := by
  rw [bytesAt_add, List.take_left' (bytesAt_length s off count)]

private theorem dropRegion (s : Buf) (off count rest : Nat) :
    (bytesAt s off (count + rest)).drop count = bytesAt s (off + count) rest := by
  rw [bytesAt_add, List.drop_left' (bytesAt_length s off count)]

theorem verifyRegions_exact (pk message : Bytes) (s : Buf) :
    verifyRegions pk message s = LeanKey.verify pk message (bytesAt s 23000 5646) := by
  rw [LeanKey.verify, bytesAt_length]
  simp only [verifyRegions, show LeanKey.SIG = 5646 by rfl, LeanKey.MSG_LEN, ne_eq, not_true_eq_false, or_false,
    LeanKey.N, LeanKey.K, LeanKey.A, LeanKey.V, Nat.reduceMul, Nat.reduceAdd,
    takeRegion s 23000 18 5628, dropRegion s 23000 18 5628,
    takeRegion s 23018 3168 2460, dropRegion s 23000 3186 2460,
    takeRegion s 26186 742 1718, dropRegion s 26186 742 1718,
    takeRegion s 26928 742 976, dropRegion s 26928 742 976]
  simp only [show @verifyRegions.match_1.{1} = @LeanKey.signLayer.match_1.{1} by rfl]

def checkReply (pk message wire : Bytes) (s : Buf) : Bool :=
  if replySize s = 5646 ∧ wire = bytesAt s 23000 5646 then verifyRegions pk message s else false

def checkedRelease (pk message wire : Bytes) (s : Buf) : Buf :=
  if checkReply pk message wire s then sealReply s else refuseDemo s

theorem checkReply_iff (pk message wire : Bytes) (s : Buf) :
    checkReply pk message wire s = true ↔
      signedBytes s = some wire ∧ LeanKey.verify pk message wire = true := by
  rw [checkReply, replySize, flag_read, signedBytes, verifyRegions_exact]
  by_cases clean : at_ s 646 = 0
  · by_cases same : wire = bytesAt s 23000 5646
    · simp [clean, same]
    · simp [clean, same, Ne.symm same]
  · simp [clean]

theorem checkedRelease_refusal (pk message wire : Bytes) (s : Buf)
    (bad : signedBytes s ≠ some wire ∨ LeanKey.verify pk message wire = false) :
    let output := checkedRelease pk message wire s
    replySize output = 0 ∧ ∀ pos, pos < arena → at_ output pos = if pos = 646 then 1 else 0 := by
  have denied : checkReply pk message wire s ≠ true := by
    intro accepted
    obtain ⟨same, verified⟩ := (checkReply_iff ..).mp accepted
    rcases bad with changed | invalid
    · exact changed same
    · rw [invalid] at verified; contradiction
  simp only [checkedRelease, ite_eq_right denied]
  exact ⟨refuse_silent s, refuse_at s⟩

theorem checkedRelease_exact (pk message wire : Bytes) (s : Buf) :
    signedBytes (checkedRelease pk message wire s) =
      if signedBytes s = some wire ∧ LeanKey.verify pk message wire = true then some wire else none := by
  simp only [checkedRelease, checkReply_iff]
  split
  · rename_i accepted
    have clean : at_ s 646 = 0 := by
      have same := accepted.1
      unfold signedBytes at same
      split at same <;> first | assumption | contradiction
    have sealed := checked_reply s
    rw [flag_read, ite_eq_right (fun bad => bad clean)] at sealed
    exact sealed.trans accepted.1
  · rw [signedBytes, refuse_at _ _ (by decide)]; simp

theorem partialReply_refused (pk message wire : Bytes) (s : Buf) (wrong : wire.length ≠ 5646) :
    replySize (checkedRelease pk message wire s) = 0 := by
  apply (checkedRelease_refusal pk message wire s (.inl ?_)).1
  intro same
  unfold signedBytes at same
  split at same
  · exact wrong ((congrArg List.length (Option.some.inj same)).symm.trans (bytesAt_length ..))
  · contradiction

theorem Journal.check_complete (s : Buf) (length pressed : UInt32) (before after : Slots) (wire : Bytes) :
    let reply := completeDemo s length pressed before.1 before.2 after.1 after.2
    let keys := LeanKey.keygen (bytesAt s 400 32) 10
    checkReply keys.1 demoMessage wire reply = true ↔
      enters s length pressed before after = true ∧ LeanKey.sign keys.2 demoMessage = some wire := by
  dsimp only
  rw [checkReply_iff, complete_spec]
  by_cases allowed : enters s length pressed before after = true
  · have message : bytesAt s 500 36 = demoMessage := by
      rw [enters, decide_eq_true_eq] at allowed
      have ticket := allowed.1
      unfold LeanKey.Fast.prepareDemo at ticket
      split at ticket
      · exact (demo_call s length pressed _ ticket).2.2.1
      · contradiction
    rw [ite_eq_left allowed, message, and_iff_right allowed]
    exact ⟨And.left, fun signed => ⟨signed, LeanKey.Spec.Correct.verify_sign _ 10 (by decide) _ _ signed⟩⟩
  · simp only [allowed, Bool.false_eq_true, ite_false, false_and, reduceCtorEq]

theorem Journal.release_complete (s : Buf) (length pressed : UInt32) (before after : Slots) (wire : Bytes) :
    let reply := completeDemo s length pressed before.1 before.2 after.1 after.2
    let keys := LeanKey.keygen (bytesAt s 400 32) 10
    signedBytes (checkedRelease keys.1 demoMessage wire reply) =
      if enters s length pressed before after = true ∧ LeanKey.sign keys.2 demoMessage = some wire
      then some wire else none := by
  dsimp only
  have accepted := check_complete s length pressed before after wire
  dsimp only at accepted
  rw [checkReply_iff] at accepted
  simp only [checkedRelease_exact, accepted]

end Spec.Fast
