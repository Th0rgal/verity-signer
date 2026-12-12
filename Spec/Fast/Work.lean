import LeanKey.Fast.Work
import Spec.Fast.Chain

namespace Spec.Fast

open LeanKey.Fast LeanKey.Keccak

theorem load_at (s : Buf) (off : UInt32) (bound : off.toNat < arena) :
    load s off = at_ s off.toNat := by
  have lt : off < 65536 := UInt32.lt_iff_toNat_lt.mpr bound
  simp only [load, dite_eq_left lt, uget_at, UInt32.toNat_toUSize]

theorem store_at (s : Buf) (off : UInt32) (value : UInt8) (bound : off.toNat < arena) (pos : Nat) :
    at_ (store s off value) pos = if off.toNat = pos then value else at_ s pos := by
  have lt : off < 65536 := UInt32.lt_iff_toNat_lt.mpr bound
  simp only [store, dite_eq_left lt, at_setB]

theorem copyLoop_at (s : Buf) (src dst len index : UInt32)
    (source : src.toNat + len.toNat ≤ arena) (target : dst.toNat + len.toNat ≤ arena)
    (apart : src.toNat + len.toNat ≤ dst.toNat ∨ dst.toNat ≤ src.toNat) (pos : Nat) :
    at_ (copyLoop s src dst len index) pos =
      if dst.toNat + index.toNat ≤ pos ∧ pos < dst.toNat + len.toNat then
        at_ s (src.toNat + (pos - dst.toNat)) else at_ s pos := by
  rw [copyLoop]
  split
  · rename_i more
    have smaller := UInt32.lt_iff_toNat_lt.mp more
    unfold arena at source target
    have inc : (index + 1).toNat = index.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
    have read : (src + index).toNat = src.toNat + index.toNat := by rw [UInt32.toNat_add]; omega
    have write : (dst + index).toNat = dst.toNat + index.toNat := by rw [UInt32.toNat_add]; omega
    have readOk : (src + index).toNat < arena := by unfold arena; omega
    have writeOk : (dst + index).toNat < arena := by unfold arena; omega
    rw [copyLoop_at _ _ _ _ _ source target apart, inc, load_at _ _ readOk, read,
      store_at _ _ _ writeOk, store_at _ _ _ writeOk, write]
    split
    · rw [ite_eq_right (by omega), ite_eq_left (by constructor <;> omega)]
    · rename_i later
      split
      · rename_i here
        rw [ite_eq_left ⟨Nat.le_of_eq here, by omega⟩, show pos - dst.toNat = index.toNat by omega]
      · rename_i different
        rw [ite_eq_right (fun hit => later ⟨by omega, hit.2⟩)]
  · rename_i stop
    rw [UInt32.lt_iff_toNat_lt] at stop
    rw [ite_eq_right (by omega)]
termination_by len.toNat - index.toNat
decreasing_by apply put_dec; assumption

structure Writes (s result : Buf) (off len : Nat) (data : LeanKey.Bytes) : Prop where
  bytes : bytesAt result off len = data
  frame : ∀ pos, pos < off ∨ off + len ≤ pos → at_ result pos = at_ s pos

theorem Writes.out {s result off len data} (written : Writes s result off len data) :
    Out off len s result := fun pos _ => written.frame pos

theorem copy_spec (s : Buf) (src dst len : UInt32)
    (source : src.toNat + len.toNat ≤ arena) (target : dst.toNat + len.toNat ≤ arena)
    (apart : src.toNat + len.toNat ≤ dst.toNat ∨ dst.toNat ≤ src.toNat) :
    Writes s (copy s src dst len) dst.toNat len.toNat (bytesAt s src.toNat len.toNat) := by
  have smallSrc : src ≤ 65536 := UInt32.le_iff_toNat_le.mpr (by unfold arena at source; simp; omega)
  have smallDst : dst ≤ 65536 := UInt32.le_iff_toNat_le.mpr (by unfold arena at target; simp; omega)
  have fitsSrc : len ≤ 65536 - src := by
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_sub_of_le _ _ smallSrc]; unfold arena at source; simp; omega
  have fitsDst : len ≤ 65536 - dst := by
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_sub_of_le _ _ smallDst]; unfold arena at target; simp; omega
  simp only [copy, decide_eq_true smallSrc, decide_eq_true smallDst, decide_eq_true fitsSrc,
    decide_eq_true fitsDst, Bool.and_self, ite_true]
  constructor
  · unfold bytesAt
    apply List.map_congr_left
    intro index member
    have := List.mem_range.mp member
    rw [copyLoop_at _ _ _ _ _ source target apart, ite_eq_left (by constructor <;> simp <;> omega)]
    simp
  · intro pos outside
    rw [copyLoop_at _ _ _ _ _ source target apart, ite_eq_right (by omega)]

def Window (off len : UInt32) : Prop := 400 ≤ off.toNat ∧ off.toNat + len.toNat ≤ arena

theorem Window.checked {off len : UInt32} (valid : Window off len) :
    400 ≤ off ∧ off ≤ 65536 ∧ len ≤ 65536 - off := by
  obtain ⟨low, fits⟩ := valid
  unfold arena at fits
  have small : off ≤ 65536 := UInt32.le_iff_toNat_le.mpr (by simp; omega)
  refine ⟨UInt32.le_iff_toNat_le.mpr low, small, ?_⟩
  rw [UInt32.le_iff_toNat_le, UInt32.toNat_sub_of_le _ _ small]; simp; omega

theorem hashWork_valid (s : Buf) (dom : UInt8) {src len dst count : UInt32}
    (input : Window src len) (output : Window dst count) :
    hashWork s dom src len dst count = sponge dom (Region.mk' src len input.1 input.2)
      (Region.mk' dst count output.1 output.2) s := by
  obtain ⟨low, small, fits⟩ := input.checked
  unfold hashWork
  rw [dite_eq_left ⟨low, small, fits, output.checked⟩]

theorem hashWork_frame (s : Buf) (dom : UInt8) {src len dst count : UInt32}
    (input : Window src len) (output : Window dst count) :
    Out dst.toNat count.toNat s (hashWork s dom src len dst count) := by
  rw [hashWork_valid s dom input output]
  simpa only [Region.off_mk', Region.len_mk'] using sponge_out_frame dom
    (Region.mk' src len input.1 input.2) (Region.mk' dst count output.1 output.2) s

theorem hashWork_keccak (s : Buf) {src len dst count : UInt32}
    (input : Window src len) (output : Window dst count) (short : count.toNat ≤ 32) :
    bytesAt (hashWork s 1 src len dst count) dst.toNat count.toNat =
      (digestBytes (keccak256 (bytesAt s src.toNat len.toNat))).take count.toNat := by
  rw [hashWork_valid s 1 input output]
  simpa only [msgL_eq, Region.off_mk', Region.len_mk', padFirst] using sponge_keccak256_take
    (Region.mk' src len input.1 input.2) (Region.mk' dst count output.1 output.2) s (by simpa using short)

theorem shakeAt_spec (s : Buf) {src len dst count : UInt32}
    (input : Window src len) (output : Window dst count) :
    bytesAt (shakeAt s src len dst count) dst.toNat count.toNat =
      shake256 (bytesAt s src.toNat len.toNat) count.toNat := by
  rw [shakeAt, hashWork_valid s 31 input output]
  simpa only [msgL_eq, Region.off_mk', Region.len_mk', shakePadFirst] using sponge_shake256
    (Region.mk' src len input.1 input.2) (Region.mk' dst count output.1 output.2) s

theorem wipeLoop_at (s : Buf) (index stop : UInt32) (bound : stop.toNat ≤ arena) (pos : Nat) :
    at_ (wipeLoop s index stop) pos =
      if index.toNat ≤ pos ∧ pos < stop.toNat then 0 else at_ s pos := by
  rw [wipeLoop]
  split
  · rename_i more
    have smaller := UInt32.lt_iff_toNat_lt.mp more
    have limit := stop.toNat_lt
    have inc : (index + 1).toNat = index.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
    rw [wipeLoop_at _ _ _ bound, inc, store_at _ _ _ (by omega)]
    split
    · rw [ite_eq_left (by constructor <;> omega)]
    · rename_i outside
      split
      · rename_i hit
        rw [ite_eq_left ⟨Nat.le_of_eq hit, by omega⟩]
      · rw [ite_eq_right (fun hit => outside ⟨by omega, hit.2⟩)]
  · rename_i stopNow
    rw [UInt32.lt_iff_toNat_lt] at stopNow
    rw [ite_eq_right (by omega)]
termination_by stop.toNat - index.toNat
decreasing_by apply put_dec; assumption

theorem sealReply_at (s : Buf) (pos : Nat) (inside : pos < arena) :
    at_ (sealReply s) pos =
      if at_ s 646 = 0 ∧ 23000 ≤ pos ∧ pos < 28646 then at_ s pos else 0 := by
  rw [sealReply, wipeLoop_at _ _ _ (by decide), wipeLoop_at _ _ _ (by decide),
    replySize, load_at _ _ (by decide)]
  unfold arena at inside
  by_cases ok : at_ s 646 = 0
  · by_cases before : pos < 23000
    · simp [ok, inside, before, show ¬23000 ≤ pos by omega]
    · by_cases after : 28646 ≤ pos
      · simp [ok, inside, after, show ¬pos < 28646 by omega]
      · simp [ok, inside, before, after, show 23000 ≤ pos by omega, show pos < 28646 by omega]
  · simp [ok, inside]; exact fun before after => False.elim (Nat.not_lt_of_le after before)

end Spec.Fast
