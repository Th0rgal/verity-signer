import LeanKey.Fast.Verify
import Spec.Fast.Reply

namespace Spec.Fast

open LeanKey.Fast

def verificationInput (pos : Nat) : Prop :=
  (432 ≤ pos ∧ pos < 450) ∨ (482 ≤ pos ∧ pos < 536) ∨ (23000 ≤ pos ∧ pos < 28646)

instance (pos : Nat) : Decidable (verificationInput pos) := by
  unfold verificationInput
  infer_instance

theorem prepareVerify_at (s : Buf) (pos : Nat) (inside : pos < arena) :
    at_ (prepareVerify s) pos =
      if at_ s 646 = 0 then (if verificationInput pos then at_ s pos else 0)
      else if pos = 646 then 1 else 0 := by
  rw [prepareVerify, flag_read]
  by_cases clean : at_ s 646 = 0
  · rw [ite_eq_right (fun bad => bad clean), ite_eq_left clean]
    simp only [wipeLoop_at _ 28646 65536 (by decide), wipeLoop_at _ 536 23000 (by decide),
      wipeLoop_at _ 450 482 (by decide), wipeLoop_at _ 0 432 (by decide), UInt32.reduceToNat]
    unfold arena at inside
    by_cases keep : verificationInput pos
    · rw [ite_eq_left keep]
      unfold verificationInput at keep
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right keep]
      unfold verificationInput at keep
      by_cases last : 28646 ≤ pos
      · rw [ite_eq_left ⟨last, inside⟩]
      rw [ite_eq_right (by omega)]
      by_cases middle : 536 ≤ pos
      · have below := Nat.lt_of_not_ge last
        rw [ite_eq_left ⟨middle, Nat.lt_of_not_ge (fun ge => keep (.inr (.inr ⟨ge, below⟩)))⟩]
      rw [ite_eq_right (by omega)]
      by_cases secret : 450 ≤ pos
      · have below := Nat.lt_of_not_ge middle
        rw [ite_eq_left ⟨secret, Nat.lt_of_not_ge (fun ge => keep (.inr (.inl ⟨ge, below⟩)))⟩]
      have below := Nat.lt_of_not_ge secret
      rw [ite_eq_right (by omega), ite_eq_left ⟨Nat.zero_le _, Nat.lt_of_not_ge (fun ge => keep (.inl ⟨ge, below⟩))⟩]
  · rw [ite_eq_left clean, ite_eq_right clean, refuse_at _ _ inside]

theorem prepareVerify_region (s : Buf) (clean : at_ s 646 = 0) (offset count : Nat)
    (withinInput : ∀ pos, offset ≤ pos → pos < offset + count → verificationInput pos) :
    bytesAt (prepareVerify s) offset count = bytesAt s offset count := by
  apply bytesAt_congr
  intro pos low high
  have keep := withinInput pos low high
  have inside : pos < arena := by unfold arena; unfold verificationInput at keep; omega
  rw [prepareVerify_at s pos inside, ite_eq_left clean, ite_eq_left keep]

theorem prepareVerify_signed (s : Buf) : signedBytes (prepareVerify s) = signedBytes s := by
  simp only [signedBytes, prepareVerify_at s 646 (by decide)]
  by_cases clean : at_ s 646 = 0
  · rw [prepareVerify_region s clean 23000 5646 (fun _ lo hi => .inr (.inr ⟨lo, hi⟩))]
    simp [clean, verificationInput]
  · simp [clean]

theorem prepareVerify_check (pk message wire : LeanKey.Bytes) (s : Buf) :
    checkReply pk message wire (prepareVerify s) = checkReply pk message wire s := by
  apply Bool.eq_iff_iff.mpr
  rw [checkReply_iff, checkReply_iff, prepareVerify_signed]

theorem prepareVerify_inputs (s : Buf) (clean : at_ s 646 = 0) :
    bytesAt (prepareVerify s) 432 18 ++ bytesAt (prepareVerify s) 482 18 =
      bytesAt s 432 18 ++ bytesAt s 482 18 ∧
    bytesAt (prepareVerify s) 500 36 = bytesAt s 500 36 := by
  rw [prepareVerify_region s clean 432 18 (fun _ lo hi => .inl ⟨lo, hi⟩),
    prepareVerify_region s clean 482 18 (fun _ lo hi => .inr (.inl ⟨lo, by omega⟩)),
    prepareVerify_region s clean 500 36 (fun _ lo hi => .inr (.inl ⟨by omega, hi⟩))]
  exact ⟨rfl, rfl⟩

def publicOffset (pos : Nat) := if pos < 18 then 432 + pos else 464 + pos

def matchPublic (s : Buf) (snapshot : ByteArray) (index : UInt32) : Bool :=
  if more : index < 72 then
    let offset := if index < 18 then 432 + index else 464 + index
    if load s offset = snapshot.data.getD index.toNat 0 then matchPublic s snapshot (index + 1)
    else false
  else true
termination_by (72 : UInt32).toNat - index.toNat
decreasing_by exact put_dec more

def prepareBound (s : Buf) (snapshot : ByteArray) : Buf :=
  if snapshot.size = 72 then
    if matchPublic s snapshot 0 then prepareVerify s else refuseDemo s
  else refuseDemo s

def publicSnapshot (request : Buf) : ByteArray :=
  ⟨((List.range 72).map fun pos => at_ request (publicOffset pos)).toArray⟩

theorem matchPublic_iff (request candidate : Buf) (index : UInt32) :
    matchPublic candidate (publicSnapshot request) index = true ↔
      ∀ pos, index.toNat ≤ pos → pos < 72 →
        at_ candidate (publicOffset pos) = at_ request (publicOffset pos) := by
  rw [matchPublic]
  split
  · rename_i more
    have small : index.toNat < 72 := UInt32.lt_iff_toNat_lt.mp more
    have inc : (index + 1).toNat = index.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
    have offset : (if index < 18 then 432 + index else 464 + index).toNat = publicOffset index.toNat := by
      simp only [publicOffset, UInt32.lt_iff_toNat_lt, UInt32.reduceToNat]
      split <;> rw [UInt32.toNat_add] <;> simp <;> omega
    have original : (publicSnapshot request).data.getD index.toNat 0 = at_ request (publicOffset index.toNat) := by
      simp [publicSnapshot, Array.getD, small]
    dsimp only
    rw [load_at _ _ (by rw [offset]; unfold publicOffset arena; split <;> omega), offset, original]
    split
    · rename_i same
      rw [matchPublic_iff, inc]
      constructor
      · intro later pos low high
        by_cases here : pos = index.toNat
        · subst pos; exact same
        · exact later pos (by omega) high
      · exact fun all pos low high => all pos (by omega) high
    · rename_i different
      exact ⟨fun impossible => by contradiction, fun all => (different (all _ (Nat.le_refl _) small)).elim⟩
  · rename_i done
    rw [UInt32.lt_iff_toNat_lt] at done
    exact ⟨fun _ pos low high => by simp at done; omega, fun _ => rfl⟩
termination_by (72 : UInt32).toNat - index.toNat
decreasing_by apply put_dec; assumption

theorem prepareBound_inputs (request candidate : Buf)
    (clean : at_ (prepareBound candidate (publicSnapshot request)) 646 = 0) :
    let prepared := prepareBound candidate (publicSnapshot request)
    bytesAt prepared 432 18 ++ bytesAt prepared 482 18 = bytesAt request 432 18 ++ bytesAt request 482 18 ∧
    bytesAt prepared 500 36 = bytesAt request 500 36 := by
  unfold prepareBound at *
  split at clean
  · rename_i sized
    rw [ite_eq_left sized]
    split at clean
    · rename_i matched
      rw [ite_eq_left matched]
      have same := (matchPublic_iff ..).mp matched
      rw [prepareVerify_at _ 646 (by decide)] at clean
      by_cases good : at_ candidate 646 = 0
      · obtain ⟨key, message⟩ := prepareVerify_inputs candidate good
        dsimp only
        rw [key, message, bytesAt_congr (s' := candidate) (s := request) (o := 432) (l := 18) (by
          intro pos low high
          have eq := same (pos - 432) (Nat.zero_le _) (by omega)
          rwa [publicOffset, ite_eq_left (by omega), Nat.add_sub_of_le low] at eq)]
        have tail (pos : Nat) (low : 482 ≤ pos) (high : pos < 536) : at_ candidate pos = at_ request pos := by
          have eq := same (pos - 464) (Nat.zero_le _) (by omega)
          rwa [publicOffset, ite_eq_right (by omega), Nat.add_sub_of_le (by omega)] at eq
        exact ⟨congrArg _ (bytesAt_congr fun pos lo hi => tail pos lo (by omega)),
          bytesAt_congr fun pos lo hi => tail pos (by omega) hi⟩
      · simp [good] at clean
    · simp [refuse_at _ 646 (by decide)] at clean
  · simp [refuse_at _ 646 (by decide)] at clean

theorem prepareBound_refusal (candidate : Buf) (snapshot : ByteArray)
    (bad : snapshot.size ≠ 72 ∨ matchPublic candidate snapshot 0 ≠ true) :
    let output := prepareBound candidate snapshot
    replySize output = 0 ∧ ∀ pos, pos < arena → at_ output pos = if pos = 646 then 1 else 0 := by
  have denied : prepareBound candidate snapshot = refuseDemo candidate := by
    unfold prepareBound
    split
    · rename_i sized
      exact ite_eq_right (bad.resolve_left (fun wrong => wrong sized))
    · rfl
  rw [denied]
  exact ⟨refuse_silent candidate, refuse_at candidate⟩

theorem prepareBound_check (request candidate : Buf) (wire : LeanKey.Bytes) :
    let prepared := prepareBound candidate (publicSnapshot request)
    checkReply (bytesAt prepared 432 18 ++ bytesAt prepared 482 18) (bytesAt prepared 500 36) wire prepared = true ↔
      matchPublic candidate (publicSnapshot request) 0 = true ∧
      signedBytes candidate = some wire ∧
      LeanKey.verify (bytesAt request 432 18 ++ bytesAt request 482 18) (bytesAt request 500 36) wire = true := by
  dsimp only
  rw [checkReply_iff]
  by_cases matched : matchPublic candidate (publicSnapshot request) 0 = true
  · have sized : (publicSnapshot request).size = 72 := by simp [publicSnapshot, ByteArray.size]
    have prepared : prepareBound candidate (publicSnapshot request) = prepareVerify candidate := by
      simp [prepareBound, sized, matched]
    rw [and_iff_right matched]
    by_cases clean : at_ (prepareBound candidate (publicSnapshot request)) 646 = 0
    · obtain ⟨key, message⟩ := prepareBound_inputs request candidate clean
      rw [key, message, prepared, prepareVerify_signed]
    · have failed : signedBytes (prepareBound candidate (publicSnapshot request)) = none := by simp [signedBytes, clean]
      rw [failed]
      rw [prepared, prepareVerify_signed] at failed
      simp [failed]
  · have denied := (prepareBound_refusal candidate _ (.inr matched)).2 646 (by decide)
    simp [signedBytes, denied, matched]

theorem captureLoop_at (request : Buf) (snapshot : PublicBuf) (index : UInt32) (pos : Nat) (small : pos < 72) :
    (captureLoop request snapshot index).data.data.getD pos 0 =
      if index.toNat ≤ pos then at_ request (publicOffset pos) else snapshot.data.data.getD pos 0 := by
  rw [captureLoop]
  split
  · rename_i more
    have bound : index.toNat < 72 := UInt32.lt_iff_toNat_lt.mp more
    have inc : (index + 1).toNat = index.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
    have offset : (publicSource index).toNat = publicOffset index.toNat := by
      simp only [publicSource, publicOffset, UInt32.lt_iff_toNat_lt, UInt32.reduceToNat]
      split <;> rw [UInt32.toNat_add] <;> simp <;> omega
    dsimp only
    rw [captureLoop_at _ _ _ pos small, inc]
    simp only [ByteArray.uset, Array.uset, getD_set, UInt32.toNat_toUSize]
    rw [load_at _ _ (by rw [offset]; unfold publicOffset arena; split <;> omega), offset]
    by_cases same : index.toNat = pos
    · subst pos; simp
    · rw [ite_eq_right same]
      split <;> split <;> first | rfl | omega
  · rename_i done
    rw [UInt32.lt_iff_toNat_lt] at done
    rw [ite_eq_right (by simp at done; omega)]
termination_by (72 : UInt32).toNat - index.toNat
decreasing_by apply put_dec; assumption

theorem capturePublic_exact (request : Buf) (snapshot : PublicBuf) :
    (capturePublic request snapshot).data = publicSnapshot request := by
  apply ByteArray.ext
  have size : (capturePublic request snapshot).data.data.size = 72 := (capturePublic request snapshot).size_eq
  apply Array.ext (by simp [size, publicSnapshot])
  intro pos inside _
  have small := size ▸ inside
  have value := captureLoop_at request snapshot 0 pos small
  simp only [UInt32.reduceToNat, Nat.zero_le, ite_true] at value
  change (capturePublic request snapshot).data.data.getD pos 0 = _ at value
  simp only [Array.getD, dite_eq_left inside] at value
  simpa [publicSnapshot] using value

theorem matchFixed_exact (candidate : Buf) (snapshot : PublicBuf) (index : UInt32) :
    matchFixed candidate snapshot index = matchPublic candidate snapshot.data index := by
  rw [matchFixed, matchPublic]
  split
  · rename_i more
    have read : snapshot.data.uget index.toUSize (publicBound snapshot index more) =
        snapshot.data.data.getD index.toNat 0 := by
      have readAt (data : ByteArray) (idx : USize) (valid : idx.toNat < data.size) :
          data.uget idx valid = data.data.getD idx.toNat 0 := by
        cases data
        simp only [ByteArray.uget, Array.getD]
        split
        · rfl
        · rename_i invalid; exact absurd valid invalid
      rw [readAt, UInt32.toNat_toUSize]
    rw [read, matchFixed_exact]
    rfl
  · rfl
termination_by (72 : UInt32).toNat - index.toNat
decreasing_by apply put_dec; assumption

theorem prepareFixed_exact (request candidate : Buf) (snapshot : PublicBuf) :
    prepareFixed candidate (capturePublic request snapshot) = prepareBound candidate (publicSnapshot request) := by
  have sized : (publicSnapshot request).size = 72 := by simp [publicSnapshot, ByteArray.size]
  rw [prepareFixed, matchFixed_exact, capturePublic_exact, prepareBound, ite_eq_left sized]

namespace Journal

def checkFixedReply (request candidate : Buf) (scratch : PublicBuf) (length pressed : UInt32)
    (before after : Slots) (wire : LeanKey.Bytes) : Bool :=
  if enters request length pressed before after then
    let prepared := prepareFixed candidate (capturePublic request scratch)
    checkReply (bytesAt prepared 432 18 ++ bytesAt prepared 482 18) (bytesAt prepared 500 36) wire prepared
  else false

theorem checkFixedReply_iff (request candidate : Buf) (scratch : PublicBuf) (length pressed : UInt32)
    (before after : Slots) (wire : LeanKey.Bytes) :
    checkFixedReply request candidate scratch length pressed before after wire = true ↔
      (∀ pos, pos < 72 → at_ candidate (publicOffset pos) = at_ request (publicOffset pos)) ∧
      signedBytes (releaseCandidate request candidate length pressed before after) = some wire := by
  rw [checkFixedReply, prepareFixed_exact, releaseCandidate_iff]
  split
  · rename_i admitted
    have checked := prepareBound_check request candidate wire
    dsimp only at checked ⊢
    rw [checked, matchPublic_iff, and_iff_right admitted]
    simp only [UInt32.reduceToNat, Nat.zero_le, true_implies]
  · rename_i denied
    simp [denied]

theorem checkFixedProvisioned_iff (request : Buf) (scratch : PublicBuf) (length pressed : UInt32)
    (before after : Slots) (wire seed : LeanKey.Bytes) (layout : KeyLayout request (LeanKey.keygen seed 10).2) :
    checkFixedReply request (signProvisionedF request) scratch length pressed before after wire = true ↔
      enters request length pressed before after = true ∧
      LeanKey.sign (LeanKey.keygen seed 10).2 (bytesAt request 500 36) = some wire := by
  rw [checkFixedReply_iff]
  have same := checkedProvisioned_exact request length pressed before after seed layout
  by_cases admitted : enters request length pressed before after = true
  · rw [checkedProvisioned, ite_eq_left admitted, ite_eq_left admitted] at same
    rw [and_iff_right admitted, ← same]
    refine ⟨And.right, fun released => ⟨?_, released⟩⟩
    have signed := ((releaseCandidate_iff ..).mp released).2.1
    have clean : at_ (signProvisionedF request) 646 = 0 := by
      unfold signedBytes at signed
      split at signed
      · assumption
      · contradiction
    intro pos inside
    apply signProvisioned_public request clean <;> unfold publicOffset <;> split <;> omega
  · simp [releaseCandidate_iff, admitted]

theorem prepareVerify_release (request candidate : Buf) (length pressed : UInt32) (before after : Slots) :
    signedBytes (releaseCandidate request (prepareVerify candidate) length pressed before after) =
      signedBytes (releaseCandidate request candidate length pressed before after) := by
  have same (wire : LeanKey.Bytes) :
      signedBytes (releaseCandidate request (prepareVerify candidate) length pressed before after) = some wire ↔
      signedBytes (releaseCandidate request candidate length pressed before after) = some wire := by
    rw [releaseCandidate_iff, releaseCandidate_iff, prepareVerify_signed]
  cases left : signedBytes (releaseCandidate request (prepareVerify candidate) length pressed before after) with
  | some wire => exact ((same wire).mp left).symm
  | none =>
    cases right : signedBytes (releaseCandidate request candidate length pressed before after) with
    | none => rfl
    | some wire => exact left.symm.trans ((same wire).mpr right)

end Journal
end Spec.Fast
