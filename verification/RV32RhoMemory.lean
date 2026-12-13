import verification.RV32RhoLayout
import verification.RV32ByteLayout

set_option autoImplicit false

namespace LeanKey.Machine.RhoMemory

open LeanNative RoundsStack RhoLayout

def Good (top : UInt32) (original current : RV32Memory.Bytes) : Prop :=
  ColumnLayout.Same original current ∧
  RV32Word.load current (top + 20) = RV32Word.load original (top + 20) ∧
  RV32Word.load current (top + 368) = RV32Word.load original (top + 368) ∧
  RV32Word.load current (top + 372) = RV32Word.load original (top + 372)

theorem extend {allowed : RV32Memory.Writable} {regs : Frame.Regs}
    {original current : RV32Memory.Bytes} (stack : Stack allowed regs) (i : Fin 87)
    (value : UInt32) (prior : Good (sp regs) original current) :
    Good (sp regs) original (RhoFetch.saved current (sp regs) value (slot (i.val + 1))) := by
  unfold slot
  split
  · rename_i spill
    obtain ⟨lo, hi, _⟩ := (layout i).2 spill
    let offset := (pos (i.val + 1)).toUInt32
    have exactPos : offset.toNat = pos (i.val + 1) := by
      change pos (i.val + 1) % 4294967296 = _
      exact Nat.mod_eq_of_lt (by omega)
    have small : offset ≤ 428 := by
      rw [UInt32.le_iff_toNat_le, exactPos]
      change pos (i.val + 1) ≤ 428
      omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro addr below
      exact (unchanged stack.apart small below current value).trans (prior.1 addr below)
    · apply (XorFrame.load_other current (sp regs) offset 20 value ?_).trans prior.2.1
      intro left right
      exact Ne.symm (ByteLayout.apart (other := 20) small (show 20 + 4 ≤ offset.toNat by omega) right left)
    · apply (XorFrame.load_other current (sp regs) offset 368 value ?_).trans prior.2.2.1
      exact ByteLayout.apart (by decide) (show offset.toNat + 4 ≤ 368 by omega)
    · apply (XorFrame.load_other current (sp regs) offset 372 value ?_).trans prior.2.2.2
      exact ByteLayout.apart (by decide) (show offset.toNat + 4 ≤ 372 by omega)
  · exact prior

theorem access {allowed : RV32Memory.Writable} {regs : Frame.Regs}
    (stack : Stack allowed regs) (i : Fin 87) :
    RhoFetch.Access allowed (sp regs) (slot (i.val + 1)) := by
  unfold slot
  split
  · rename_i spill
    obtain ⟨_, hi, aligned⟩ := (layout i).2 spill
    let index : Fin 108 := ⟨pos (i.val + 1) / 4, by omega⟩
    have address : pos (i.val + 1) = 4 * index.val := aligned
    change RV32Memory.wordAllowed allowed (sp regs + (pos (i.val + 1)).toUInt32) = true
    rw [address]
    exact stack.words index
  · trivial

end LeanKey.Machine.RhoMemory

#print axioms LeanKey.Machine.RhoMemory.extend
#print axioms LeanKey.Machine.RhoMemory.access
