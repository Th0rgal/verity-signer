import verification.RV32LoopWindow
import verification.RV32StoreValue

set_option autoImplicit false

namespace LeanKey.Machine.LoopStoreValue

open LeanNative LeanKey.Fast LaneXor

def written (data : RV32Memory.Bytes) (lane low high : UInt32) : RV32Memory.Bytes :=
  let addr := fun k => Wipe.base + UInt32.ofNat (8 * lane.toNat + k)
  let data := RV32Memory.put data (addr 0) low.toUInt8
  let data := RV32Memory.put data (addr 1) (low >>> 8).toUInt8
  let data := RV32Memory.put data (addr 2) (low >>> 16).toUInt8
  let data := RV32Memory.put data (addr 3) (low >>> 24).toUInt8
  let data := RV32Memory.put data (addr 4) high.toUInt8
  let data := RV32Memory.put data (addr 5) (high >>> 8).toUInt8
  let data := RV32Memory.put data (addr 6) (high >>> 16).toUInt8
  RV32Memory.put data (addr 7) (high >>> 24).toUInt8

private theorem bound {lane : UInt32} (active : lane < 17) {k : Nat} (small : k < 8) :
    8 * lane.toNat + k < arena := by
  change lane.toNat < 17 at active
  change _ < 65536
  omega

private theorem put_byte {data : RV32Memory.Bytes} {input : Buf} (rep : Frame.Represents data input)
    {lane : UInt32} (active : lane < 17) (k : UInt32) (small : k < 8) (v : UInt64) :
    Frame.Represents
      (RV32Memory.put data (Wipe.base + UInt32.ofNat (8 * lane.toNat + k.toNat))
        (v >>> (8 * k.toUInt64)).toUInt8)
      (put input lane k v (UInt32.lt_trans active (by decide)) small) := by
  have fits := bound active (UInt32.lt_iff_toNat_lt.mp small)
  have offset : UInt32.ofNat (8 * lane.toNat + k.toNat) = 8 * lane + k := by
    rw [UInt32.ofNat_add, UInt32.ofNat_mul, UInt32.ofNat_toNat, UInt32.ofNat_toNat]; rfl
  have range : (8 * lane + k).toNat < arena := by
    rw [← offset, UInt32.toNat_ofNat', Nat.mod_eq_of_lt]; exact fits
    exact Nat.lt_trans fits (by decide)
  rw [offset]
  have step := Frame.store_byte rep _ (v >>> (8 * k.toUInt64)).toUInt8 range
  simpa only [store, dite_eq_left (show 8 * lane + k < 65536 from range), setB, put] using step

theorem refines {data : RV32Memory.Bytes} {input : Buf} {lane : UInt32}
    (rep : Frame.Represents data input) (active : lane < 17) (low high : UInt32) :
    Frame.Represents (written data lane low high)
      (st input lane (pair low high) (UInt32.lt_trans active (by decide))) := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := StoreValue.split_bytes low high
  dsimp only at b0 b1 b2 b3 b4 b5 b6 b7
  simp only [written, st, ← b0, ← b1, ← b2, ← b3, ← b4, ← b5, ← b6, ← b7]
  apply put_byte _ active 7 (by decide) (pair low high)
  apply put_byte _ active 6 (by decide) (pair low high)
  apply put_byte _ active 5 (by decide) (pair low high)
  apply put_byte _ active 4 (by decide) (pair low high)
  apply put_byte _ active 3 (by decide) (pair low high)
  apply put_byte _ active 2 (by decide) (pair low high)
  apply put_byte _ active 1 (by decide) (pair low high)
  apply put_byte _ active 0 (by decide) (pair low high)
  exact rep

theorem saved (data : RV32Memory.Bytes) {lane : UInt32} (active : lane < 17) (low high : UInt32)
    {top : UInt32} (apart : LaneSweep.Apart top) (slot : UInt32) (small : slot ≤ 172) :
    RV32Word.load (written data lane low high) (top + slot) = RV32Word.load data (top + slot) := by
  have keep (k : Nat) (hk : k < 8) (m : RV32Memory.Bytes) (b : UInt8) :
      RV32Word.load (RV32Memory.put m (Wipe.base + UInt32.ofNat (8 * lane.toNat + k)) b)
        (top + slot) = RV32Word.load m (top + slot) := by
    have same := LaneSweep.apart_byte apart small (Frame.arena_bound _ (bound active hk))
    apply RV32Word.load_congr
    · have diff := Ne.symm (same 0 (by decide))
      rw [UInt32.add_zero] at diff
      exact ite_eq_right diff
    all_goals exact ite_eq_right (Ne.symm (same _ (by decide)))
  simp (disch := decide) only [written, keep]

end LeanKey.Machine.LoopStoreValue

#print axioms LeanKey.Machine.LoopStoreValue.refines
#print axioms LeanKey.Machine.LoopStoreValue.saved
