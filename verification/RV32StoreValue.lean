import verification.RV32SplitBytes
import verification.RV32AddressEntry

set_option autoImplicit false

namespace LeanKey.Machine.StoreValue

open LeanNative LeanKey.Fast LaneXor

def written (data : RV32Memory.Bytes) (low high : UInt32) : RV32Memory.Bytes :=
  let data := RV32Memory.put data (Wipe.base + 0) low.toUInt8
  let data := RV32Memory.put data (Wipe.base + 1) (low >>> 8).toUInt8
  let data := RV32Memory.put data (Wipe.base + 2) (low >>> 16).toUInt8
  let data := RV32Memory.put data (Wipe.base + 3) (low >>> 24).toUInt8
  let data := RV32Memory.put data (Wipe.base + 4) high.toUInt8
  let data := RV32Memory.put data (Wipe.base + 5) (high >>> 8).toUInt8
  let data := RV32Memory.put data (Wipe.base + 6) (high >>> 16).toUInt8
  RV32Memory.put data (Wipe.base + 7) (high >>> 24).toUInt8

theorem refines {data : RV32Memory.Bytes} {input : Buf} (rep : Frame.Represents data input)
    (low high : UInt32) : Frame.Represents (written data low high) (st input 0 (pair low high) (by decide)) := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := split_bytes low high
  dsimp only at b0 b1 b2 b3 b4 b5 b6 b7
  simp only [written, ← b0, ← b1, ← b2, ← b3, ← b4, ← b5, ← b6, ← b7]
  repeat' apply Frame.store_byte _ _ _ (by decide)
  exact rep

end LeanKey.Machine.StoreValue

#print axioms LeanKey.Machine.StoreValue.refines
