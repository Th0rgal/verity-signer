import verification.RV32ChiSweep
import verification.RV32RoundKeep

set_option autoImplicit false

namespace LeanKey.Machine.ChiKeep

open LeanNative LeanNative.RV32Leaf LeanKey.Fast RoundsStack RoundKeep

theorem head {allowed : RV32Memory.Writable} {regs : Frame.Regs} (stack : Stack allowed regs)
    (data : RV32Memory.Bytes) (lo hi : UInt32) :
    Kept (sp regs) data (ChiHeadStores.saved data (sp regs) lo hi) := by
  intro slot bound
  have fits : slot.toNat ≤ 428 := by omega
  have skip (prior : RV32Memory.Bytes) (pos val : UInt32) (lower : 332 ≤ pos.toNat)
      (upper : pos.toNat ≤ 348) :
      RV32Word.load (RV32Word.store prior (sp regs + pos) val) (sp regs + slot) =
        RV32Word.load prior (sp regs + slot) := by
    apply XorFrame.load_other
    rcases bound with small | large
    · intro left right
      exact Ne.symm (ByteLayout.apart (pos := pos) (other := slot)
        (by change pos.toNat ≤ 428; omega) (by omega) right left)
    · exact ByteLayout.apart fits (by omega)
  simp (disch := first | exact fits | decide) only [ChiHeadStores.saved, ChiWrite.loadPut stack, skip]

theorem advance {fetch : Fetch} (read : ChiHead.Code fetch) (stores : ChiHeadStores.Code fetch)
    (code : ChiSweep.Code fetch) {allowed : RV32Memory.Writable} (permits : Wipe.Permits allowed)
    {regs : Frame.Regs} (stack : Stack allowed regs) {input : Buf} {mid : RV32Memory.Machine}
    (ready : PiSweep.Exit (sp regs) input mid) :
    ∃ final, RV32Memory.run fetch allowed 9506 mid = some final ∧
      Kept (sp regs) mid.data final.data ∧ ChiSave.Exit (sp regs) (chiF input 0) final ∧
      ChiSpills.Saved (sp regs) final.data (chiF input 0) := by
  obtain ⟨prior, load, computed, same⟩ := ChiStart.advance read code.runtime permits stack ready
  obtain ⟨first, store, stored⟩ := ChiWrite.advance stores code.runtime permits stack computed
  have headRun := (RV32Memory.run_append load 90).trans store
  obtain ⟨final, tailRun, kept, done⟩ := ChiSweep.refines code permits stack (ChiEntry.initial stored)
  refine ⟨final, (RV32Memory.run_append headRun 9144).trans tailRun, ?_, ?_, ChiSpills.recover stack stored kept⟩
  case refine_2 =>
    rw [chiF, dite_eq_left (by decide)]
    exact done
  obtain ⟨pc, top, base, _⟩ := computed
  have write := ChiHeadStores.run stores code.runtime permits stack prior.cpu.regs prior.data top base
  rw [← pc, top] at write
  have exactRun := (RV32Memory.run_append load 90).trans write
  rw [headRun] at exactRun
  have before : Kept (sp regs) mid.data first.data := by
    rw [Option.some.inj exactRun, same]
    exact head stack _ _ _
  apply RoundKeep.trans before
  intro slot bound
  apply kept slot
  rcases bound with small | ⟨lower, upper⟩
  · exact .inl (Nat.le_trans small (by decide))
  · exact .inr ⟨Nat.le_trans (by decide) lower, upper⟩

end LeanKey.Machine.ChiKeep

#print axioms LeanKey.Machine.ChiKeep.head
#print axioms LeanKey.Machine.ChiKeep.advance
