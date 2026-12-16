import Spec.Fast.Layers
import Spec.Correct
import Spec.Fast.Dispatch

namespace Spec.Fast

open LeanKey.Fast LeanKey.Keccak
open LeanKey (Bytes SecretKey position signLayer)

def choose (sk : SecretKey) (message : Bytes) :=
  let initial := LeanKey.keccak256 (sk.prf ++ sk.P ++ LeanKey.FRAME ++ message)
  LeanKey.randomizer sk message LeanKey.ATTEMPTS (LeanKey.toNat (initial.take LeanKey.N))

def afterChoice (sk : SecretKey) (random : Bytes) (index : Nat) (indices : List Nat) :=
  let pair := position index 0
  let fors := LeanKey.forsSign sk.P sk.S pair.1 pair.2 indices
  allLayersRef sk index (random ++ fors.2) fors.1

theorem sign_reference (sk : SecretKey) (message : Bytes) (size : message.length = LeanKey.MSG_LEN) :
    LeanKey.sign sk message = (choose sk message).bind (fun item => afterChoice sk item.1 item.2.1 item.2.2) := by
  rw [LeanKey.sign, ite_eq_right (show ¬ message.length ≠ LeanKey.MSG_LEN from fun wrong => wrong size)]
  unfold choose
  dsimp only
  cases LeanKey.randomizer sk message LeanKey.ATTEMPTS
      (LeanKey.toNat ((LeanKey.keccak256 (sk.prf ++ sk.P ++ LeanKey.FRAME ++ message)).take LeanKey.N)) with
  | none => rfl
  | some item =>
    obtain ⟨random, index, indices⟩ := item
    simp only [Option.bind_some, afterChoice, allLayersRef, lastTwoRef]
    cases position index 0 with
    | mk tree leaf =>
      dsimp only
      cases LeanKey.forsSign sk.P sk.S tree leaf indices with
      | mk message opening =>
        dsimp only
        cases signLayer sk index 0 message with
        | none => rfl
        | some pair =>
          obtain ⟨part, root⟩ := pair
          simp only
          cases signLayer sk index 1 root with
          | none => rfl
          | some pair =>
            obtain ⟨last, top⟩ := pair
            simp only
            cases signLayer sk index 2 top <;> rfl

def continueSign (mid : Buf) :=
  let index := indexF mid
  allLayers (forsSignF mid (index >>> 5) (index &&& 31)) index

theorem sign_step (s : Buf) : signF s =
    if load (randomizerF s) 646 ≠ 0 then randomizerF s else continueSign (randomizerF s) := by
  rfl

theorem lower_marked (s : Buf) (layer index dst : UInt32) (marked : at_ s 646 ≠ 0)
    (low : 4096 ≤ dst.toNat) (fits : dst.toNat + 652 ≤ arena) :
    at_ (lowerF s layer index dst) 646 ≠ 0 := by
  have failed := wots_marked s layer (index >>> 5) (index &&& 31) dst marked low fits
  simp only [lowerF, flag_read, ite_eq_left failed]
  exact failed

theorem layer_checkpoints (s : Buf) (index : UInt32) (marked : at_ s 646 ≠ 0) :
    at_ (continueSign s) 646 ≠ 0 ∧ at_ (allLayers s index) 646 ≠ 0 ∧
    at_ (lastTwo s index) 646 ≠ 0 ∧ at_ (topLayer s index) 646 ≠ 0 := by
  have first (buf : Buf) (idx : UInt32) (dirty : at_ buf 646 ≠ 0) : at_ (allLayers buf idx) 646 ≠ 0 := by
    have failed := lower_marked buf 0 idx 26186 dirty (by decide) (by decide)
    simp only [allLayers, flag_read, ite_eq_left failed]
    exact failed
  refine ⟨first _ _ ?_, first s index marked, ?_, ?_⟩
  · rw [(fors_sign_spec s (indexF s >>> 5) (indexF s &&& 31)).2 646 (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    exact marked
  · have failed := lower_marked s 1 (index >>> 5) 26928 marked (by decide) (by decide)
    simp only [lastTwo, flag_read, ite_eq_left failed]
    exact failed
  · have failed := wots_marked s 2 0 index 27670 marked (by decide) (by decide)
    simp only [topLayer, flag_read, ite_eq_left failed]
    exact failed

theorem sign_marked (s : Buf) (marked : at_ s 646 ≠ 0) :
    let result := signF s
    let reply := if load result 646 ≠ 0 then refuseDemo result else sealReply result
    signedBytes result = none ∧ replySize reply = 0 ∧
      ∀ pos, pos < arena → at_ reply pos = if pos = 646 then 1 else 0 := by
  have failed : at_ (randomizerF s) 646 ≠ 0 := by
    rcases randomizer_effect s 646 (by decide) (by decide) (by decide) (by decide) with same | changed
    · rw [same]; exact marked
    rw [changed.2]; decide
  dsimp only
  rw [sign_step, flag_read, ite_eq_left failed, flag_read, ite_eq_left failed,
    signedBytes, ite_eq_right failed, replySize, flag_read, refuse_at _ _ (by decide)]
  exact ⟨rfl, rfl, refuse_at _⟩

theorem sign_found (s : Buf) (sk : SecretKey) (layout : KeyLayout s sk) (standard : sk.b = 10)
    (random : Bytes) (index : Nat) (indices : List Nat)
    (found : selected (randomizerF s) = some (random, index, indices))
    (valid : (position index 2).2 < 2 ^ sk.b) :
    signedBytes (signF s) = afterChoice sk random index indices := by
  let mid := randomizerF s
  let opened := forsSignF mid (indexF mid >>> 5) (indexF mid &&& 31)
  have prefixResult := selected_fors s sk layout random index indices found
  change selected mid = _ at found
  rw [selected] at found
  split at found
  · rename_i clear
    have eqIndex : (indexF mid).toNat = index := (Prod.mk.inj (Prod.mk.inj (Option.some.inj found)).2).1
    subst index
    have bound := index_bound mid
    rw [standard, (layer_positions _ bound).2.2] at valid
    have limit : indexF mid >>> 10 < 1024 := UInt32.lt_iff_toNat_lt.mpr valid
    have rest := layers_spec opened sk prefixResult.2.2.2 standard prefixResult.2.2.1 _ bound limit
    rw [sign_step, flag_read, ite_eq_right (show ¬ at_ mid 646 ≠ 0 from fun wrong => wrong clear)]
    rw [show continueSign (randomizerF s) = allLayers opened (indexF mid) by rfl, rest]
    unfold opened mid
    rw [prefixResult.1, prefixResult.2.1]; rfl
  · contradiction

theorem sign_spec (s : Buf) (sk : SecretKey) (layout : KeyLayout s sk) (standard : sk.b = 10)
    (clean : at_ s 646 = 0) : signedBytes (signF s) = LeanKey.sign sk (bytesAt s 500 36) := by
  have selection : selected (randomizerF s) = choose sk (bytesAt s 500 36) :=
    randomizer_spec s sk standard clean layout.pub layout.prf layout.root
  rw [sign_reference sk _ (by rw [bytesAt_length]; rfl)]
  cases result : choose sk (bytesAt s 500 36) with
  | none =>
    rw [result, selected] at selection
    split at selection
    · contradiction
    · rename_i failed
      rw [sign_step, flag_read, ite_eq_left failed, signedBytes, ite_eq_right failed]; rfl
  | some item =>
    obtain ⟨random, index, indices⟩ := item
    simp only [Option.bind_some]
    have bound := (LeanKey.Spec.randomizer_ok (sk := sk) (m := bytesAt s 500 36) _ _ result).2.1
    exact sign_found s sk layout standard random index indices (selection.trans result) bound

theorem keyed_sign (s : Buf) : signedBytes (signF (keygenF s)) =
    LeanKey.sign (LeanKey.keygen (bytesAt s 400 32) 10).2 (bytesAt s 500 36) := by
  have keyed := keygen_spec s
  rw [sign_spec _ _ keyed.1 rfl keyed.2.1, keyed.2.2]

/-- Standard-profile signing from an arena, specified entirely by the List port. -/
def standardSign (s : Buf) : Option Bytes :=
  LeanKey.sign (LeanKey.keygen (bytesAt s 400 32) 10).2 (bytesAt s 500 36)

/-- Host observation only. The firmware keeps the result in the arena. -/
def standardSignFast (s : Buf) : Option Bytes := signedBytes (signF (keygenF s))

@[csimp] theorem standardSign_eq_fast : @standardSign = @standardSignFast :=
  funext fun s => (keyed_sign s).symm

theorem checked_reply (s : Buf) :
    signedBytes (if load s 646 ≠ 0 then refuseDemo s else sealReply s) = signedBytes s := by
  rw [flag_read]
  split
  · rename_i failed
    rw [signedBytes, refuse_at _ _ (by decide), signedBytes, ite_eq_right failed]; simp
  · rename_i ok
    have clear := Decidable.of_not_not ok
    have flag : at_ (sealReply s) 646 = 0 := by rw [sealReply_at _ _ (by decide)]; simp
    rw [signedBytes, signedBytes, flag, clear, ite_eq_left rfl, ite_eq_left rfl]
    apply congrArg some
    apply bytesAt_congr
    intro pos left right
    rw [sealReply_at _ _ (by unfold arena; omega), ite_eq_left ⟨clear, left, right⟩]

namespace Journal

theorem complete_spec (s : Buf) (length pressed : UInt32) (before after : Slots) :
    signedBytes (completeDemo s length pressed before.1 before.2 after.1 after.2) =
      if enters s length pressed before after then
        LeanKey.sign (LeanKey.keygen (bytesAt s 400 32) 10).2 (bytesAt s 500 36)
      else none := by
  rw [dispatch]
  split
  · have clear : load (keygenF s) 646 = 0 := (flag_read _).trans (keygen_spec s).2.1
    dsimp only
    rw [ite_eq_right (show ¬ load (keygenF s) 646 ≠ 0 from fun wrong => wrong clear), checked_reply, keyed_sign]
  · rw [signedBytes, refuse_at _ _ (by decide)]; simp

theorem release_exact {s : Buf} {length pressed : UInt32} {before after : Slots}
    (sent : Released s length pressed before after) :
    let reply := completeDemo s length pressed before.1 before.2 after.1 after.2
    let keys := LeanKey.keygen (bytesAt s 400 32) 10
    let signature := bytesAt reply 23000 5646
    replySize reply = 5646 ∧ LeanKey.sign keys.2 demoMessage = some signature ∧
      LeanKey.verify keys.1 demoMessage signature = true := by
  have committed := release_commit sent
  have allowed : enters s length pressed before after = true := by
    rw [enters, decide_eq_true_eq]
    exact ⟨committed.2.2.1 ▸ committed.2.1, committed.2.2.1⟩
  have exactReply := complete_spec s length pressed before after
  rw [ite_eq_left allowed, committed.2.2.2, signedBytes] at exactReply
  rw [Released, replySize, flag_read] at sent
  split at sent
  · rename_i ok
    rw [ite_eq_left ok] at exactReply
    refine ⟨?_, exactReply.symm, LeanKey.Spec.Correct.verify_sign _ 10 (by decide) _ _ exactReply.symm⟩
    rw [replySize, flag_read, ite_eq_left ok]
  · contradiction

end Journal
end Spec.Fast
