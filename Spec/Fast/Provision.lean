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

private theorem copyLoop_before (s : Buf) (src dst len index : UInt32) (pos : Nat)
    (before : pos < dst.toNat) (fits : dst.toNat + len.toNat ≤ arena) :
    at_ (copyLoop s src dst len index) pos = at_ s pos := by
  rw [copyLoop]
  split
  · rename_i more
    have small := UInt32.lt_iff_toNat_lt.mp more
    unfold arena at fits
    have write : (dst + index).toNat = dst.toNat + index.toNat := by rw [UInt32.toNat_add]; omega
    rw [copyLoop_before _ _ _ _ _ pos before fits, store_at _ _ _ (by unfold arena; omega),
      ite_eq_right (by omega)]
  · rfl
termination_by len.toNat - index.toNat
decreasing_by apply put_dec; assumption

private theorem path_before (s : Buf) (base width leaf dst height level : UInt32) (pos : Nat)
    (before : pos < dst.toNat) (notFlag : pos ≠ 646)
    (fits : dst.toNat + 18 * (height.toNat - level.toNat) ≤ arena) :
    at_ (pathF s base width leaf dst height level) pos = at_ s pos := by
  rw [pathF]
  split
  · rename_i more
    have small := UInt32.lt_iff_toNat_lt.mp more
    have := height.toNat_lt
    unfold arena at fits
    have next : (dst + 18).toNat = dst.toNat + 18 := by rw [UInt32.toNat_add]; simp; omega
    have inc : (level + 1).toNat = level.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
    rw [path_before _ _ _ _ _ _ _ pos (by omega) notFlag (by unfold arena; omega), copy]
    split
    · exact copyLoop_before _ _ _ _ _ _ before (by unfold arena; simp; omega)
    · simp [store_at _ 646 _ (by decide), Ne.symm notFlag]
  · rfl
termination_by height.toNat - level.toNat
decreasing_by apply put_dec; assumption

theorem lower_public (s : Buf) (layer index dst : UInt32) (low : 23000 ≤ dst.toNat)
    (high : dst.toNat + 742 ≤ 28648) (clean : at_ s 646 = 0)
    (success : at_ (lowerF s layer index dst) 646 = 0) (pos : Nat) (left : 400 ≤ pos) (right : pos < 536) :
    at_ (lowerF s layer index dst) pos = at_ s pos := by
  let tree := index >>> 5
  let leaf := index &&& 31
  let signed := wotsSignF s layer tree leaf dst
  have step : lowerF s layer index dst =
      if at_ signed 646 ≠ 0 then signed else rebuild signed layer tree leaf dst := by
    simp only [lowerF, flag_read]; rfl
  rw [step] at success ⊢
  split at success
  · contradiction
  · rename_i ok
    have clear := Decidable.not_not.mp ok
    rw [ite_eq_right ok, rebuild]
    have off : (dst + 652).toNat = dst.toNat + 652 := by rw [UInt32.toNat_add]; simp; omega
    rw [path_before _ _ _ _ _ _ _ pos (by omega) (by omega) (by unfold arena; simp [off]; omega)]
    have frame := (tree_spec signed layer tree 4096 32 5 (by decide) (by decide) (by decide)).2.2
    rw [frame pos left (.inl (by omega)) (.inl (by omega)) (.inl (by simp; omega))]
    exact (wots_sign_spec s layer tree leaf dst clean (by omega) (by unfold arena; omega)).2 clear
      pos left (.inl (by omega)) (.inl (by omega)) (.inl (by omega))

theorem top_public (s : Buf) (leaf : UInt32) (clean : at_ s 646 = 0)
    (success : at_ (topLayer s leaf) 646 = 0) (pos : Nat) (left : 400 ≤ pos) (right : pos < 536) :
    at_ (topLayer s leaf) pos = at_ s pos := by
  simp only [topLayer, flag_read] at success ⊢
  split at success
  · contradiction
  · rename_i ok
    rw [ite_eq_right ok, finishTop, (copy_spec _ 3900 28502 144 (by decide) (by decide) (by decide)).frame
      pos (.inl (by simp; omega)), path_before _ _ _ _ _ _ _ pos (by simp; omega) (by omega) (by decide)]
    exact (wots_sign_spec s 2 0 leaf 27670 clean (by decide) (by decide)).2 (Decidable.not_not.mp ok)
      pos left (.inl (by omega)) (.inl (by omega)) (.inl (by simp; omega))

theorem signProvisioned_public (request : Buf) (success : at_ (signProvisionedF request) 646 = 0)
    (pos : Nat) (left : 400 ≤ pos) (right : pos < 536) :
    at_ (signProvisionedF request) pos = at_ request pos := by
  let ready := store request 646 0
  let mid := randomizerF ready
  let index := indexF mid
  let opened := forsSignF mid (index >>> 5) (index &&& 31)
  let first := lowerF opened 0 index 26186
  let second := lowerF first 1 (index >>> 5) 26928
  have step : signProvisionedF request =
      if at_ mid 646 ≠ 0 then mid else if at_ first 646 ≠ 0 then first else
        if at_ second 646 ≠ 0 then second else topLayer second (index >>> 10) := by
    simp only [signProvisionedF, sign_step, continueSign, allLayers, lastTwo, flag_read]; rfl
  rw [step] at success ⊢
  split at success
  · rename_i failed; exact (failed success).elim
  rename_i midOk
  split at success
  · rename_i failed; exact (failed success).elim
  rename_i firstOk
  split at success
  · rename_i failed; exact (failed success).elim
  rename_i secondOk
  have openedOk : at_ opened 646 = 0 :=
    ((fors_sign_spec mid (index >>> 5) (index &&& 31)).2 646 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (Decidable.not_not.mp midOk)
  rw [ite_eq_right midOk, ite_eq_right firstOk, ite_eq_right secondOk,
    top_public second (index >>> 10) (Decidable.not_not.mp secondOk) success pos left right]
  exact (lower_public first 1 (index >>> 5) 26928 (by decide) (by decide) (Decidable.not_not.mp firstOk)
    (Decidable.not_not.mp secondOk) pos left right).trans <|
    (lower_public opened 0 index 26186 (by decide) (by decide) openedOk (Decidable.not_not.mp firstOk)
      pos left right).trans <|
    ((fors_sign_spec mid (index >>> 5) (index &&& 31)).2 pos left (.inl (by omega)) (.inl (by omega)) (.inl (by omega))
      (.inl (by omega))).trans <|
    (randomizer_frame ready pos left (.inl right) (by omega) (.inl (by omega)) (.inl (by omega))).trans
      (by simp [ready, store_at request 646 0 (by decide), show 646 ≠ pos by omega])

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

open LeanKey.Fast.Journal

/-- The live restored-key entry uses exactly the gate counted by `Visit.count`. -/
theorem provisioned_dispatch (s : Buf) (length pressed : UInt32) (before after : Slots) :
    completeProvisionedDemo s length pressed before.1 before.2 after.1 after.2 =
      if enters s length pressed before after then
        let signed := signProvisionedF s
        if load signed 646 ≠ 0 then refuseDemo signed else sealReply signed
      else refuseDemo s := by
  simp only [completeProvisionedDemo, enters, ack]
  split <;> rename_i h <;> simp [h]

def ProvisionedRelease (s : Buf) (length pressed : UInt32) (before after : Slots) : Prop :=
  replySize (completeProvisionedDemo s length pressed before.1 before.2 after.1 after.2) ≠ 0

/-- No key-layout or signing-success premise is needed for ticket accounting. -/
theorem provisioned_commit {s : Buf} {length pressed : UInt32} {before after : Slots}
    (sent : ProvisionedRelease s length pressed before after) :
    Atomic standardLimit before after ∧ ack standardLimit before after ≠ 0 ∧
    ack standardLimit before after = prepareDemo s length pressed before.1 before.2 ∧
    length.toNat = 36 ∧ pressed.toNat = 1 ∧ high before < 340000 ∧
    bytesAt s 500 36 = demoMessage := by
  rw [ProvisionedRelease, provisioned_dispatch] at sent
  split at sent
  · rename_i passed
    obtain ⟨ticket, same⟩ := of_decide_eq_true passed
    have nonzero : ack standardLimit before after ≠ 0 := same.symm ▸ ticket
    refine ⟨?_, nonzero, same, ?_⟩
    · rw [exact_readback] at nonzero
      split at nonzero
      · exact .inr ⟨nonzero, by assumption⟩
      · exact (nonzero rfl).elim
    · have positive : (prepareDemo s length pressed before.1 before.2).toNat ≠ 0 :=
        fun h => ticket (UInt32.toNat_inj.mp h)
      unfold prepareDemo at positive
      split at positive
      · rw [demo_ticket, recovery] at positive
        split at positive
        · assumption
        · exact (positive rfl).elim
      · exact (positive rfl).elim
  · exact (sent (refuse_silent s)).elim

theorem provisioned_strict {first second : Buf} {l₁ l₂ p₁ p₂ : UInt32}
    {before committed later final : Slots}
    (one : ProvisionedRelease first l₁ p₁ before committed)
    (trace : NoRollback standardLimit committed later)
    (two : ProvisionedRelease second l₂ p₂ later final) :
    (ack standardLimit before committed).toNat < (ack standardLimit later final).toNat := by
  obtain ⟨step, accepted, _⟩ := provisioned_commit one
  obtain ⟨next, again, _⟩ := provisioned_commit two
  exact acknowledged_strict step accepted trace next again

/-- Count nonempty replies at the restored-key entry, including no reply on a cut. -/
def provisionedReplies : Slots → List Visit → Nat
  | _, [] => 0
  | before, v :: rest =>
    let issued := match v.invoked with
      | none => 0
      | some s => if replySize (completeProvisionedDemo s v.length v.pressed before.1 before.2
          v.after.1 v.after.2) = 0 then 0 else 1
    issued + provisionedReplies v.after rest

theorem provisioned_count (before : Slots) (visits : List Visit) :
    provisionedReplies before visits ≤ entries before visits := by
  induction visits generalizing before with
  | nil => exact Nat.le_refl 0
  | cons v rest ih =>
    simp only [provisionedReplies, entries, Visit.count]
    apply Nat.add_le_add _ (ih v.after)
    cases v.invoked with
    | none => exact Nat.le_refl 0
    | some s =>
      simp only [provisioned_dispatch]
      split
      · split <;> split <;> decide
      · rw [refuse_silent, ite_eq_left rfl]
        exact Nat.le_refl 0

theorem provisioned_lifetime {initial before : Slots} {attempts : Nat} {visits : List Visit}
    (prior : History initial before attempts) (run : Serialized before visits) :
    high initial + attempts + provisionedReplies before visits ≤ 340000 :=
  Nat.le_trans (Nat.add_le_add_left (provisioned_count before visits) _) (execution_bound prior run)

end Journal
end Spec.Fast
