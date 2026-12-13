import verification.RV32PiValue

set_option autoImplicit false

namespace LeanKey.Machine.PiView

open LeanNative LeanKey.Fast RhoPointers LaneXor ThetaValue

def ordinal (pos : UInt32) : Nat :=
  if pos.toNat / 8 = 1 then pos.toNat - 8 else
    (if pos.toNat % 40 < 8 then 8 else 48) + pos.toNat / 40 * 8 + pos.toNat % 8

def view (index : Lane) (data : RV32Memory.Bytes) (pos : UInt32) :=
  ThetaParity.bytes data (offset index (ordinal pos))

theorem inverse : ∀ i : Fin 88, ordinal (offset 0 i.val) = i.val := by decide +kernel

theorem read (index : Lane) (data : RV32Memory.Bytes) (i : Fin 88) :
    view index data (offset 0 i.val) = data (Wipe.base + offset index i.val) := by
  rw [view, inverse]; rfl

def physical (index : Lane) (slot : Fin 11) : UInt32 :=
  if slot.val = 0 then lane index else
    let col := if slot.val < 6 then (lane index + 4) % 5 else (lane index + 1) % 5
    let row := (slot.val - 1) % 5
    if row = 0 then col else col + (5 * row).toUInt32

def logical (slot : Fin 11) := offset 0 (slot.val * 8)

set_option maxHeartbeats 6000000 in
theorem layout : ∀ index : Lane, ∀ slot : Fin 11, physical index slot < 25 ∧
    ∀ byte : Fin 8, offset index (ordinal (logical slot + byte.val.toUInt32)) =
      8 * physical index slot + byte.val.toUInt32 := by decide +kernel

theorem load {data : RV32Memory.Bytes} {buf : Buf} (rep : Frame.Represents data buf)
    (index : Lane) (slot : Fin 11) :
    pair (limb (view index data) (logical slot)) (limb (view index data) (logical slot + 4)) =
      ld buf (physical index slot) (UInt32.lt_trans (layout index slot).1 (by decide)) := by
  have entry (byte : Fin 8) : view index data (logical slot + byte.val.toUInt32) =
      ThetaParity.bytes data (8 * physical index slot + byte.val.toUInt32) := by
    rw [view, (layout index slot).2 byte]
  have rewriteLimb (off : UInt32) (small : off = 0 ∨ off = 4) :
      limb (view index data) (logical slot + off) =
      limb (ThetaParity.bytes data) (8 * physical index slot + off) := by
    unfold limb
    simp only [UInt32.add_assoc]
    rcases small with rfl | rfl
    · congr 1
      · exact entry 0
      · exact entry 1
      · exact entry 2
      · exact entry 3
    · congr 1
      · exact entry 4
      · exact entry 5
      · exact entry 6
      · exact entry 7
  have first := rewriteLimb 0 (.inl rfl)
  simp only [UInt32.add_zero] at first
  rw [first, rewriteLimb 4 (.inr rfl), ThetaParity.limb_load, ThetaParity.limb_load]
  exact RoundsColumnValue.load rep _ (layout index slot).1

theorem bound : ∀ index : Lane, lane index < 25 := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem computed {data : RV32Memory.Bytes} {buf : Buf} (rep : Frame.Represents data buf)
    (index : Lane) :
    pair (PiValue.low (view index data)) (PiValue.high (view index data)) =
      theta buf (lane index) (bound index) := by
  unfold PiValue.low PiValue.high
  rw [pair_xor, pair_xor, ThetaFinish.rot1]
  simp only [PiValue.column, parity, pair_xor, theta, col, UInt64.xor_assoc]
  have each := load rep index
  have combine {a b c d : UInt64} (first : a = b) (second : c = d) : a ^^^ c = b ^^^ d :=
    congrArg₂ (· ^^^ ·) first second
  have rotated := congrArg (fun x => rotF x 1) (combine (each 6) (combine (each 7)
    (combine (each 8) (combine (each 9) (each 10)))))
  exact combine (each 0) (combine (each 1) (combine (each 2) (combine (each 3)
    (combine (each 4) (combine (each 5) rotated)))))

end LeanKey.Machine.PiView

#print axioms LeanKey.Machine.PiView.inverse
#print axioms LeanKey.Machine.PiView.read
#print axioms LeanKey.Machine.PiView.layout
#print axioms LeanKey.Machine.PiView.load
#print axioms LeanKey.Machine.PiView.computed
