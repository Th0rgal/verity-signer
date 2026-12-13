import verification.RV32RoundsLane

set_option autoImplicit false

namespace LeanKey.Machine.ColumnLayout

open LeanNative RoundsStack

def pc (index : Nat) : UInt32 := 0x60062642 + UInt32.ofNat (82 * index)

def offset (index : Fin 10) : UInt32 := UInt32.ofNat (32 + 40 * (index.val / 2) + 4 * (index.val % 2))

def slot (index : Fin 10) : UInt32 := UInt32.ofNat (360 - 4 * index.val)

def Words (top : UInt32) (original current : RV32Memory.Bytes) (count : Nat) : Prop :=
  ∀ index : Fin 10, index.val < count → RV32Word.load current (top + slot index) =
    RV32Word.load original (Wipe.base + offset index)

theorem slots : ∀ index : Fin 10, slot index ≤ 428 ∧
    slot index = UInt32.ofNat (4 * (90 - index.val)) ∧ pc index.val + 82 = pc (index.val + 1) := by
  decide +kernel

theorem addresses : ∀ index : Fin 10, ∀ pos : Fin 4,
    Wipe.base ≤ Wipe.base + (offset index + UInt32.ofNat pos.val) ∧
    Wipe.base + (offset index + UInt32.ofNat pos.val) < Wipe.limit := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem separate : ∀ index prior : Fin 10, prior.val < index.val → ∀ left right : Fin 4,
    XorFrame.byteOffset (slot prior) left ≠ XorFrame.byteOffset (slot index) right := by decide +kernel

def Same (original current : RV32Memory.Bytes) : Prop :=
  ∀ addr, addr < Wipe.limit → current addr = original addr

theorem read {original current : RV32Memory.Bytes} (same : Same original current) (index : Fin 10) :
    RV32Word.load current (Wipe.base + offset index) = RV32Word.load original (Wipe.base + offset index) := by
  have zero : Wipe.base + (offset index + 0) < Wipe.limit := (addresses index 0).2
  rw [UInt32.add_zero] at zero
  apply RV32Word.load_congr <;> apply same
  all_goals try rw [UInt32.add_assoc]
  all_goals first
    | exact zero
    | exact (addresses index 1).2
    | exact (addresses index 2).2
    | exact (addresses index 3).2

def spill (top : UInt32) (current : RV32Memory.Bytes) (index : Fin 10) :=
  RV32Word.store current (top + slot index) (RV32Word.load current (Wipe.base + offset index))

theorem extend {allowed : RV32Memory.Writable} {regs : Frame.Regs} (stack : Stack allowed regs)
    {original current : RV32Memory.Bytes} (index : Fin 10) (same : Same original current)
    (prior : Words (sp regs) original current index.val) :
    Same original (spill (sp regs) current index) ∧
    Words (sp regs) original (spill (sp regs) current index) (index.val + 1) := by
  constructor
  · intro addr below
    rw [spill, unchanged stack.apart (slots index).1 below, same addr below]
  · intro earlier bound
    rcases Nat.lt_succ_iff_lt_or_eq.mp bound with lt | eq
    · rw [spill, XorFrame.load_other _ _ _ _ _ (separate index earlier lt), prior earlier lt]
    · have equal := Fin.ext eq
      subst earlier
      rw [spill, RV32Word.load_store, read same]

end LeanKey.Machine.ColumnLayout

#print axioms LeanKey.Machine.ColumnLayout.slots
#print axioms LeanKey.Machine.ColumnLayout.addresses
#print axioms LeanKey.Machine.ColumnLayout.separate
#print axioms LeanKey.Machine.ColumnLayout.read
#print axioms LeanKey.Machine.ColumnLayout.extend
