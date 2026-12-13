import verification.RV32ChiEntry
import Spec.Fast.Loops

set_option autoImplicit false

namespace LeanKey.Machine.ChiSpills

open LeanNative LeanKey.Fast RoundsStack

def Saved (top : UInt32) (data : RV32Memory.Bytes) (buf : Buf) :=
  let word := fun offset => RV32Word.load data (top + offset)
  let low := word 336
  let high := word 348
  LaneXor.pair low high = ld buf 0 (by decide) ∧
    word 332 = ((high <<< 16) ||| (low >>> 16)) ∧ word 344 = high >>> 8 ∧ word 340 = high >>> 16

theorem recover {allowed : RV32Memory.Writable} {regs : Frame.Regs} (stack : Stack allowed regs)
    {buf : Buf} {mid final : RV32Memory.Machine} (ready : ChiWrite.Ready (sp regs) buf mid)
    (kept : ChiEntry.Kept (sp regs) mid.data final.data) :
    Saved (sp regs) final.data (chiF buf 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, prior, computed, writes⟩ := ready
  obtain ⟨_, _, _, _, pair, _⟩ := computed
  have zero : ld (chiF buf 0) 0 (by decide) = ChiStart.value buf :=
    (_root_.Spec.Fast.chiF_spec buf 0).2 0 (by decide) (by decide)
  unfold ChiEntry.Kept at kept
  simp (disch := decide) only [Saved, kept, writes, ChiHeadStores.saved, ChiWrite.loadPut stack,
    XorFrame.load_other, RV32Word.load_store, zero, pair, and_self]

end LeanKey.Machine.ChiSpills

#print axioms LeanKey.Machine.ChiSpills.recover
