import verification.RV32PackedWord
import verification.RV32PackWords
import verification.RV32Complete

set_option autoImplicit false

namespace LeanKey.Machine.RoundsColumnValue

open LeanNative LeanKey.Fast _root_.Spec.Fast

open PackedWord

private theorem high (a b c d : UInt8) :
    word a b c d = ((c.toUInt32 <<< 16) ||| (a.toUInt32 ||| (b.toUInt32 <<< 8))) |||
      (d.toUInt32 <<< 24) := by
  rw [low, UInt32.or_assoc, UInt32.or_comm (d.toUInt32 <<< 24), ← UInt32.or_assoc]

theorem load50 {data : RV32Memory.Bytes} {buf : Buf} (rep : Frame.Represents data buf)
    (lane : UInt32) (active : lane < 50) :
    (RV32Word.load data (Wipe.base + 8 * lane)).toUInt64 |||
      ((RV32Word.load data (Wipe.base + (8 * lane + 4))).toUInt64 <<< 32) =
      ld buf lane active := by
  let addr := Wipe.base + 8 * lane
  let b := fun k : UInt32 => data (addr + k)
  have read (k : UInt32) (small : k < 8) :
      b k = at_ buf (8 * lane.toNat + k.toNat) := by
    have fits : 8 * lane.toNat + k.toNat < arena := by
      change lane.toNat < 50 at active
      change k.toNat < 8 at small
      change _ < 65536
      omega
    simpa only [b, addr, UInt32.ofNat_add, UInt32.ofNat_mul, UInt32.ofNat_toNat,
      show UInt32.ofNat 8 = 8 by rfl, UInt32.add_assoc]
      using rep _ fits
  have lo : RV32Word.load data addr = word (b 0) (b 1) (b 2) (b 3) := by
    simp [RV32Word.load, word, b]
  have hi : RV32Word.load data (addr + 4) = word (b 4) (b 5) (b 6) (b 7) := by
    simp [RV32Word.load, word, b, UInt32.add_assoc]
  rw [← UInt32.add_assoc Wipe.base, lo, hi, low, high, PackWords.join]
  simp (disch := decide) only [LanePack.pack, ld, byte, uget_at,
    off active, read,
    show 8 * (0 : UInt32).toUInt64 = 0 by rfl, UInt64.shiftLeft_zero]
  rfl

theorem load {data : RV32Memory.Bytes} {buf : Buf} (rep : Frame.Represents data buf)
    (lane : UInt32) (active : lane < 25) :
    (RV32Word.load data (Wipe.base + 8 * lane)).toUInt64 |||
      ((RV32Word.load data (Wipe.base + (8 * lane + 4))).toUInt64 <<< 32) =
      ld buf lane (UInt32.lt_trans active (by decide)) :=
  load50 rep lane (UInt32.lt_trans active (by decide))

end LeanKey.Machine.RoundsColumnValue

#print axioms LeanKey.Machine.RoundsColumnValue.load50
#print axioms LeanKey.Machine.RoundsColumnValue.load
