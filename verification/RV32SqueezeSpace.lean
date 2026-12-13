import verification.RV32SqueezeRestart

set_option autoImplicit false

namespace LeanKey.Machine.SqueezeSpace

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def window (lane addr : UInt32) := decide (Wipe.base ≤ addr ∧ addr < lane + 204)
def narrow (lane addr : UInt32) := decide (Wipe.base ≤ addr ∧ addr < lane + 176)

def Site (lane : UInt32) := lane = 0x611ffec0 ∨ lane = 0x611ffe80 ∨ lane = 0x611ffdd0 ∨ lane = 0x611ffe70

theorem rounds (nested : Bool) {regs : Frame.Regs} {lane : UInt32}
    (position : LaneDispatch.sp regs = lane) (sites : SqueezeSpace.Site lane) :
    RoundsStack.Stack (if nested then narrow lane else window lane) regs := by
  have apart (off : UInt32) (small : off < 176) : Wipe.limit ≤ lane + off := by
    rcases sites with rfl | rfl | rfl | rfl <;> simp only [Wipe.limit, UInt32.le_iff_toNat_le,
      UInt32.toNat_add, UInt32.reduceToNat, UInt32.lt_iff_toNat_lt] at * <;> omega
  have first : FirstLane.Stack (if nested then narrow lane else window lane) regs := by
    constructor
    unfold FirstLane.Space XorFrame.Accessible
    change XorFrame.sp (FirstLane.caller regs) = _ at position
    rw [position]
    refine ⟨?_, ?_, ?_, ?_, ?_, apart⟩
    all_goals cases nested <;> rcases sites with rfl | rfl | rfl | rfl <;> decide +kernel
  have dispatch : LaneDispatch.Stack (if nested then narrow lane else window lane) regs := by
    refine ⟨first, ?_⟩
    rw [position]; simp only [LaneSweep.parts, List.forall_mem_cons]
    cases nested <;> rcases sites with rfl | rfl | rfl | rfl <;> decide +kernel
  have eight : EightBytes.Stack (if nested then narrow lane else window lane) regs := by
    refine ⟨⟨⟨⟨⟨dispatch, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_, ?_⟩
    all_goals rw [position]
    all_goals try first | unfold InputGate.Access | unfold ThirdRead.Access | unfold SixthGate.Access
                        | unfold SeventhGate.Access | unfold EighthGate.Access
    all_goals cases nested <;> rcases sites with rfl | rfl | rfl | rfl <;> decide +kernel
  refine ⟨eight, ?_, ?_⟩
  · rw [RoundsStack.sp, position]; cases nested <;> rcases sites with rfl | rfl | rfl | rfl <;> decide +kernel
  · intro off small; rw [RoundsStack.sp, position]
    rcases sites with rfl | rfl | rfl | rfl <;> simp only [Wipe.limit, UInt32.reduceAdd, UInt32.reduceSub,
      UInt32.le_iff_toNat_le, UInt32.toNat_add, UInt32.reduceToNat, UInt32.lt_iff_toNat_lt] at * <;> omega

theorem layout {rom : Fetch} {regs : Frame.Regs} {lane : UInt32}
    (stack : SqueezeEntry.Stack (window lane) regs) (position : LaneDispatch.sp regs = lane)
    (sites : SqueezeSpace.Site lane)
    (protectedBytes : ∀ addr, rom addr ≠ none → window lane addr = false) :
    SqueezeRestart.Space rom (window lane) (narrow lane) regs := by
  refine ⟨stack, rounds true position sites, ?_, ?_, ?_, ?_, ?_, protectedBytes, ?_⟩
  · intro addr lo hi
    apply decide_eq_true
    exact ⟨lo, UInt32.lt_trans hi (by rcases sites with rfl | rfl | rfl | rfl <;> decide)⟩
  · rcases sites with rfl | rfl | rfl | rfl <;> decide +kernel
  · rcases sites with rfl | rfl | rfl | rfl <;> decide +kernel
  · intro addr inside
    obtain ⟨lo, hi⟩ := of_decide_eq_true inside
    exact decide_eq_true ⟨lo, UInt32.lt_trans hi (by rcases sites with rfl | rfl | rfl | rfl <;> decide)⟩
  · intro addr above
    rw [SqueezeEntry.sp, position] at above
    exact decide_eq_false (fun h => (UInt32.not_lt.mpr above) h.2)
  · rw [SqueezeEntry.sp, position]
    rcases sites with rfl | rfl | rfl | rfl <;> decide

end LeanKey.Machine.SqueezeSpace

#print axioms LeanKey.Machine.SqueezeSpace.rounds
#print axioms LeanKey.Machine.SqueezeSpace.layout
