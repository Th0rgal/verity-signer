import Spec.Fast.FixedRelease
import Spec.Fast.VerifyDigest

namespace Tests.MutantsReply

open LeanKey.Fast Spec.Fast

def VerificationRequired (check : LeanKey.Bytes → LeanKey.Bytes → LeanKey.Bytes → Buf → Bool) : Prop :=
  ∀ pk message wire buffer, check pk message wire buffer = true → LeanKey.verify pk message wire = true

def CleanupRequired (finish : Buf → Buf) : Prop :=
  ∀ buffer, at_ buffer 646 = 0 → ∀ pos, pos < arena → (pos < 23000 ∨ 28646 ≤ pos) →
    at_ (finish buffer) pos = 0

def skipVerify (_pk _message wire : LeanKey.Bytes) (buffer : Buf) : Bool :=
  decide (replySize buffer = 5646 ∧ wire = bytesAt buffer 23000 5646)

def skipCleanup (buffer : Buf) : Buf := buffer

theorem verification_required : VerificationRequired checkReply := by
  intro pk message wire buffer accepted
  exact ((checkReply_iff ..).mp accepted).2

theorem cleanup_required : CleanupRequired sealReply := by
  intro buffer _ pos inside outside
  rw [sealReply_at _ _ inside, ite_eq_right (by omega)]

theorem reject_skipVerify : ¬ VerificationRequired skipVerify := by
  intro safe
  let scratch : Buf := ⟨⟨Array.replicate arena 0xa5⟩, by simp [ByteArray.size]⟩
  let buffer := store scratch 646 0
  have clean : at_ buffer 646 = 0 := by rw [store_at _ _ _ (by decide)]; rfl
  have verified := safe [] demoMessage (bytesAt buffer 23000 5646) buffer (by
    simp [skipVerify, replySize, flag_read, clean])
  rw [LeanKey.verify, ite_eq_left (Or.inl (by decide))] at verified
  exact Bool.false_ne_true verified

theorem reject_skipCleanup : ¬ CleanupRequired skipCleanup := by
  intro safe
  let scratch : Buf := ⟨⟨Array.replicate arena 0⟩, by simp [ByteArray.size]⟩
  let marked := store scratch 400 0xa5
  have clean : at_ (store marked 646 0) 646 = 0 := by rw [store_at _ _ _ (by decide)]; rfl
  have erased := safe _ clean 400 (by decide) (.inl (by decide))
  rw [skipCleanup, store_at _ _ _ (by decide), ite_eq_right (by decide),
    store_at _ _ _ (by decide), ite_eq_left (by decide)] at erased
  exact (by decide : (0xa5 : UInt8) ≠ 0) erased

def BindingRequired (prepare : Buf → ByteArray → Buf) : Prop :=
  ∀ request candidate, at_ (prepare candidate (publicSnapshot request)) 646 = 0 →
    ∀ pos, pos < 72 → at_ candidate (publicOffset pos) = at_ request (publicOffset pos)

theorem binding_required : BindingRequired prepareBound := by
  intro request candidate clean pos small
  by_cases same : matchPublic candidate (publicSnapshot request) 0 = true
  · exact (matchPublic_iff ..).mp same pos (Nat.zero_le _) small
  · have denied := (prepareBound_refusal candidate _ (.inr same)).2 646 (by decide)
    rw [denied] at clean
    contradiction

theorem reject_skipBinding : ¬ BindingRequired (fun candidate _ => prepareVerify candidate) := by
  intro safe
  let scratch : Buf := ⟨⟨Array.replicate arena 0⟩, by simp [ByteArray.size]⟩
  let request := store scratch 535 0xc3
  let candidate := store (store request 535 0xc2) 646 0
  have clean : at_ candidate 646 = 0 := by rw [store_at _ _ _ (by decide)]; rfl
  have preserved := safe request candidate (by
    rw [prepareVerify_at _ 646 (by decide), ite_eq_left clean, ite_eq_right (by decide)]) 71 (by decide)
  change at_ candidate 535 = at_ request 535 at preserved
  rw [store_at _ _ _ (by decide), ite_eq_right (by decide), store_at _ _ _ (by decide),
    ite_eq_left (by decide), store_at _ _ _ (by decide), ite_eq_left (by decide)] at preserved
  exact (by decide : (0xc2 : UInt8) ≠ 0xc3) preserved

def CaptureRequired (capture : Buf → PublicBuf → PublicBuf) : Prop :=
  ∀ request scratch, (capture request scratch).data = publicSnapshot request

theorem capture_required : CaptureRequired capturePublic := capturePublic_exact

theorem reject_staleSnapshot : ¬ CaptureRequired (fun _ scratch => scratch) := by
  intro safe
  let blank : Buf := ⟨⟨Array.replicate arena 0⟩, by simp [ByteArray.size]⟩
  let old := store blank 535 0xc2
  let current := store blank 535 0xc3
  let scratch : PublicBuf := ⟨publicSnapshot old, by simp [publicSnapshot, ByteArray.size]⟩
  have same : publicSnapshot old = publicSnapshot current := safe current scratch
  have byte (buffer : Buf) : (publicSnapshot buffer).data.getD 71 0 = at_ buffer 535 := by
    simp [publicSnapshot, Array.getD, publicOffset]
  have different := (byte old).symm.trans ((congrArg (fun bytes => bytes.data.getD 71 0) same).trans (byte current))
  rw [store_at _ _ _ (by decide), store_at _ _ _ (by decide), ite_eq_left (by decide),
    ite_eq_left (by decide)] at different
  exact (by decide : (0xc2 : UInt8) ≠ 0xc3) different

def PressRequired (release : Buf → Buf → PublicBuf → UInt32 → UInt32 → Journal.Slots → Journal.Slots → Buf) : Prop :=
  ∀ request candidate scratch length before after,
    signedBytes (release request candidate scratch length 0 before after) = none

theorem press_required : PressRequired Journal.releaseFixed := by
  intro request candidate scratch length before after
  have denied : Journal.enters request length 0 before after = false := by
    simp [Journal.enters, prepareDemo, demoTicket]
  simp [Journal.releaseFixed, denied, signedBytes, refuse_at candidate 646 (by decide)]

theorem reject_uncheckedCandidate : ¬ PressRequired (fun _ candidate _ _ _ _ _ => sealReply candidate) := by
  intro safe
  let blank : Buf := ⟨⟨Array.replicate arena 0xa5⟩, by simp [ByteArray.size]⟩
  let candidate := store blank 646 0
  let scratch : PublicBuf := ⟨publicSnapshot blank, by simp [publicSnapshot, ByteArray.size]⟩
  have clean : at_ candidate 646 = 0 := by rw [store_at _ _ _ (by decide)]; rfl
  have refused := safe blank candidate scratch 36 (0, 0) (1, 0)
  have result := checked_reply candidate
  rw [flag_read, ite_eq_right (fun bad => bad clean), refused, signedBytes, ite_eq_left clean] at result
  exact Bool.false_ne_true (congrArg Option.isSome result)

def RandomizerBound (stage : Buf → Buf) : Prop :=
  ∀ input, bytesAt (stage input) 700 18 = bytesAt input 23000 18

theorem randomizer_bound : RandomizerBound stageVerifyDigest := by
  intro input
  have staged := (stageVerifyDigest_writes input).bytes
  rw [show 132 = 18 + 114 by rfl, bytesAt_add, List.append_assoc, List.append_assoc,
    List.append_assoc] at staged
  have front := congrArg (List.take 18) staged
  rwa [List.take_left' (bytesAt_length ..), List.take_left' (bytesAt_length ..)] at front

def staleRandomizer (input : Buf) : Buf := stageVerifyDigest (store input 23000 (at_ input 700))

theorem staleRandomizer_rejected : ¬ RandomizerBound staleRandomizer := by
  intro bound
  let blank : Buf := ⟨⟨Array.replicate arena 0⟩, by simp [ByteArray.size]⟩
  let input := store (store blank 700 0) 23000 1
  have same := bound input
  rw [staleRandomizer, randomizer_bound] at same
  have first := congrArg List.head? same
  change some (at_ (store input 23000 (at_ input 700)) 23000) = some (at_ input 23000) at first
  rw [store_at _ _ _ (by decide), ite_eq_left (by decide)] at first
  unfold input at first
  rw [store_at _ _ _ (by decide), ite_eq_right (by decide), store_at _ _ _ (by decide),
    ite_eq_left (by decide), store_at _ _ _ (by decide), ite_eq_left (by decide)] at first
  contradiction

def ForsOrder (left : UInt32 → UInt32 → Bool) : Prop :=
  ∀ selected height, selected < 1024 → height < 10 →
    (left selected height = true ↔ selected.toNat / 2 ^ height.toNat % 2 = 0)

theorem fors_order : ForsOrder (fun selected height => decide ((selected >>> height) &&& 1 = 0)) := by
  intro selected height _ level
  rw [decide_eq_true_eq, verifyFors_even selected height level]

theorem staleDirection_rejected : ¬ ForsOrder (fun selected _ => decide (selected &&& 1 = 0)) := by
  intro safe
  have wrong := safe 2 1 (by decide) (by decide)
  exact (by decide : ¬ ((2 : UInt32).toNat / 2 ^ (1 : UInt32).toNat % 2 = 0)) (wrong.mp rfl)

def RootRequired (check : Buf → Bool) : Prop :=
  ∀ input, check input = true → bytesAt input 610 18 = bytesAt input 482 18

theorem root_required : RootRequired (fun input => matchRoot input 0) := by
  intro input matched
  exact (matchRoot_exact input).mp matched

theorem skippedFirstByte_rejected : ¬ RootRequired (fun input => matchRoot input 1) := by
  intro safe
  let blank : Buf := ⟨⟨Array.replicate arena 0⟩, by simp [ByteArray.size]⟩
  let input := store blank 610 1
  have zero (pos : Nat) (inside : pos < arena) : at_ blank pos = 0 := by
    simp [blank, at_, inside]
  have partialMatch : matchRoot input 1 = true := by
    apply (matchRoot_iff ..).mpr
    intro pos low high
    simp only [UInt32.reduceToNat] at low
    unfold input
    rw [store_at _ _ _ (by decide), store_at _ _ _ (by decide)]
    simp only [UInt32.reduceToNat, ite_eq_right (by omega : ¬ 610 = 610 + pos),
      ite_eq_right (by omega : ¬ 610 = 482 + pos)]
    rw [zero _ (by unfold arena; omega), zero _ (by unfold arena; omega)]
  have all := (matchRoot_exact input).mpr (safe input partialMatch)
  have first := (matchRoot_iff input 0).mp all 0 (by decide) (by decide)
  unfold input at first
  simp only [Nat.add_zero, store_at _ _ _ (by decide : (610 : UInt32).toNat < arena),
    UInt32.reduceToNat, ite_true, ite_eq_right (by decide : ¬ 610 = 482), zero 482 (by decide)] at first
  contradiction

def FailureWipe (finish : Buf → Buf) : Prop :=
  ∀ input, at_ input 646 ≠ 0 → ∀ pos, pos < arena →
    at_ (finish input) pos = if pos = 646 then 1 else 0

theorem failure_wipe : FailureWipe verifySealF := by
  intro input failed pos inside
  rw [verifySealF, flag_read, ite_eq_left failed, refuse_at _ _ inside]

theorem staleReply_rejected : ¬ FailureWipe (fun input =>
    if load input 646 ≠ 0 then input else verifySealF input) := by
  intro safe
  let blank : Buf := ⟨⟨Array.replicate arena 0⟩, by simp [ByteArray.size]⟩
  let input := store (store blank 23000 42) 646 1
  have failed : at_ input 646 ≠ 0 := by
    unfold input
    rw [store_at _ _ _ (by decide), ite_eq_left (by decide)]
    decide
  have wiped := safe input failed 23000 (by decide)
  dsimp only at wiped
  rw [flag_read, ite_eq_left failed, ite_eq_right (by decide)] at wiped
  unfold input at wiped
  rw [store_at _ _ _ (by decide), ite_eq_right (by decide), store_at _ _ _ (by decide),
    ite_eq_left (by decide)] at wiped
  exact (by decide : (42 : UInt8) ≠ 0) wiped

end Tests.MutantsReply
