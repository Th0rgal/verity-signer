import verification.RV32RoundsColumn

set_option autoImplicit false

namespace LeanKey.Machine.ByteLayout

open LeanNative RoundsStack

def pc (index : Nat) : UInt32 := 0x60062976 + UInt32.ofNat (20 * index - 2 * (index - 17))

def short (index : Fin 27) : Bool := decide (17 ≤ index.val)

def offset (index : Fin 27) : UInt32 := UInt32.ofNat (8 + 40 * (index.val / 8) + index.val % 8)

def slot (index : Fin 27) : UInt32 := UInt32.ofNat (320 - 4 * index.val)

def Words (top : UInt32) (original current : RV32Memory.Bytes) (count : Nat) : Prop :=
  ∀ index : Fin 27, index.val < count → RV32Word.load current (top + slot index) =
    (original (Wipe.base + offset index)).toUInt32

def Preserved (top : UInt32) (original current : RV32Memory.Bytes) : Prop :=
  ∀ pos : UInt32, 324 ≤ pos → pos ≤ 428 →
    RV32Word.load current (top + pos) = RV32Word.load original (top + pos)

theorem slots : ∀ index : Fin 27, slot index ≤ 320 ∧
    slot index = UInt32.ofNat (4 * (80 - index.val)) ∧
    pc index.val + (if short index then 18 else 20) = pc (index.val + 1) ∧
    Wipe.base ≤ Wipe.base + offset index ∧ Wipe.base + offset index < Wipe.limit := by decide +kernel

theorem apart {pos other : UInt32} (bound : pos ≤ 428) (gap : other.toNat + 4 ≤ pos.toNat)
    (left right : Fin 4) : XorFrame.byteOffset pos left ≠ XorFrame.byteOffset other right := by
  have convert (base : UInt32) (index : Fin 4) :
      XorFrame.byteOffset base index = base + UInt32.ofNat index.val := by
    unfold XorFrame.byteOffset
    split
    · subst index; exact (UInt32.add_zero base).symm
    · rfl
  rw [convert, convert]
  intro eq
  have same := congrArg UInt32.toNat eq
  simp only [UInt32.toNat_add, UInt32.toNat_ofNat'] at same
  change pos.toNat ≤ 428 at bound
  change (pos.toNat + left.val % 4294967296) % 4294967296 =
    (other.toNat + right.val % 4294967296) % 4294967296 at same
  omega

theorem ordered : ∀ index prior : Fin 27, prior.val < index.val →
    (slot index).toNat + 4 ≤ (slot prior).toNat := by decide +kernel

def spill (top : UInt32) (current : RV32Memory.Bytes) (index : Fin 27) :=
  RV32Word.store current (top + slot index) (current (Wipe.base + offset index)).toUInt32

theorem extend {allowed : RV32Memory.Writable} {regs : Frame.Regs} (stack : Stack allowed regs)
    {original current : RV32Memory.Bytes} (index : Fin 27) (same : ColumnLayout.Same original current)
    (prior : Words (sp regs) original current index.val) (saved : Preserved (sp regs) original current) :
    ColumnLayout.Same original (spill (sp regs) current index) ∧
    Words (sp regs) original (spill (sp regs) current index) (index.val + 1) ∧
    Preserved (sp regs) original (spill (sp regs) current index) := by
  refine ⟨?_, ?_, ?_⟩
  · intro addr below
    rw [spill, unchanged stack.apart (UInt32.le_trans (slots index).1 (by decide)) below, same addr below]
  · intro earlier bound
    rcases Nat.lt_succ_iff_lt_or_eq.mp bound with lt | eq
    · have safe := apart (UInt32.le_trans (slots earlier).1 (by decide)) (ordered index earlier lt)
      rw [spill, XorFrame.load_other _ _ _ _ _ safe, prior earlier lt]
    · have equal := Fin.ext eq
      subst earlier
      rw [spill, RV32Word.load_store, same _ (slots index).2.2.2.2]
  · intro pos lo hi
    have small : (slot index).toNat ≤ 320 := (slots index).1
    have gap : (slot index).toNat + 4 ≤ pos.toNat := Nat.le_trans (Nat.add_le_add_right small 4) lo
    rw [spill, XorFrame.load_other _ _ _ _ _ (apart hi gap), saved pos lo hi]

end LeanKey.Machine.ByteLayout

#print axioms LeanKey.Machine.ByteLayout.slots
#print axioms LeanKey.Machine.ByteLayout.apart
#print axioms LeanKey.Machine.ByteLayout.ordered
#print axioms LeanKey.Machine.ByteLayout.extend
