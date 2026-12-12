import LeanNative.Semantics.RV32Memory
import Spec.Fast.Frame

set_option autoImplicit false

namespace LeanKey.Machine.LanePack

open LeanNative LeanKey.Fast _root_.Spec.Fast

def Values (data : RV32Memory.Bytes) (sp : UInt32) (s : Fast.Buf) (i : UInt32) : Prop :=
  RV32Word.load data (sp + 60) = (at_ s (8 * i.toNat + 0)).toUInt32 ∧
  RV32Word.load data (sp + 56) = (at_ s (8 * i.toNat + 1)).toUInt32 ∧
  RV32Word.load data (sp + 44) = (at_ s (8 * i.toNat + 2)).toUInt32 ∧
  RV32Word.load data (sp + 40) = (at_ s (8 * i.toNat + 3)).toUInt32 ∧
  RV32Word.load data (sp + 36) = (at_ s (8 * i.toNat + 4)).toUInt32 ∧
  RV32Word.load data (sp + 32) = (at_ s (8 * i.toNat + 5)).toUInt32 ∧
  RV32Word.load data (sp + 28) = (at_ s (8 * i.toNat + 6)).toUInt32 ∧
  RV32Word.load data (sp + 24) = (at_ s (8 * i.toNat + 7)).toUInt32

def pack (a b c d e f g h : UInt32) : UInt64 :=
  a.toUInt64 ||| (b.toUInt64 <<< 8) ||| (c.toUInt64 <<< 16) ||| (d.toUInt64 <<< 24) |||
    (e.toUInt64 <<< 32) ||| (f.toUInt64 <<< 40) ||| (g.toUInt64 <<< 48) ||| (h.toUInt64 <<< 56)

theorem roundtrip {data : RV32Memory.Bytes} {sp : UInt32} {s : Fast.Buf} {i : UInt32}
    (hi : i < 50) (values : Values data sp s i) :
    let word := fun slot => RV32Word.load data (sp + slot)
    pack (word 60) (word 56) (word 44) (word 40) (word 36) (word 32) (word 28) (word 24) =
      ld s i hi := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := values
  dsimp only
  rw [a, b, c, d, e, f, g, h]
  simp only [ld, byte, uget_at]
  simp (disch := decide) only [off hi]
  simp [pack]

/-- Swapping the first two spills moves the single set bit into the next byte. -/
theorem swapped_first_two : pack 0 1 0 0 0 0 0 0 ≠ pack 1 0 0 0 0 0 0 0 := by decide

end LeanKey.Machine.LanePack

#print axioms LeanKey.Machine.LanePack.roundtrip
#print axioms LeanKey.Machine.LanePack.swapped_first_two
