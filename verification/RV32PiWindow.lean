import verification.RV32PiDispatch
import verification.RV32PiView
import verification.RV32PiGate
import verification.RV32PiIndex
import verification.RV32RhoValues

set_option autoImplicit false

namespace LeanKey.Machine.PiWindow

open LeanNative LeanNative.RV32Leaf RhoPointers

def Ready (index : Lane) (top : UInt32) (original : RV32Memory.Bytes)
    (after : Frame.Regs) (data : RV32Memory.Bytes) :=
  PiInputs.Inputs after (fun pos => RV32Word.load data (top + pos)) (PiView.view index original)

theorem assemble (index : Lane) (top : UInt32) (original : RV32Memory.Bytes)
    (loaded : RV32Memory.Machine) (chosen : Frame.Regs)
    (selected : PiDispatch.Selected index loaded.cpu.regs chosen) (spEq : chosen 2 = top)
    (first : RV32Word.load loaded.data (top + 368) = (original (Wipe.base + offset index 0)).toUInt32)
    (words : ∀ i : Fin 87, RhoLayout.dst (i.val + 1) = 10 →
      RV32Word.load loaded.data (top + (RhoLayout.pos (i.val + 1)).toUInt32) =
        (original (Wipe.base + offset index (i.val + 1))).toUInt32)
    (raw : ∀ n : Nat, 1 ≤ n → n ≤ 87 → RhoLayout.dst n ≠ 10 → loaded.cpu.regs (RhoLayout.dst n) =
        (original (Wipe.base + offset index n)).toUInt32) :
    Ready index top original (PiGate.registers (PiIndex.registers chosen))
      (PiGate.saved chosen loaded.data) := by
  have seen (n : Nat) (fits : n < 88) :
      PiView.view index original (offset 0 n) = original (Wipe.base + offset index n) :=
    PiView.read index original ⟨n, fits⟩
  constructor
  · intro pos ⟨lo, hi, aligned⟩
    have bound : pos ≤ 428 := UInt32.le_trans hi (by decide)
    have low : 36 ≤ pos.toNat := lo
    dsimp only
    rw [PiGate.saved, spEq, XorFrame.load_other _ _ 32 pos _ (ByteLayout.apart bound low),
      XorFrame.load_other _ _ 28 pos _ (ByteLayout.apart bound (by change 32 ≤ pos.toNat; omega))]
    by_cases start : pos = 368
    · subst pos
      rw [seen _ (by decide)]
      exact first
    obtain ⟨i, n, spill, slot⟩ := PiInputs.inverse pos lo hi aligned start
    rw [← n, seen _ (Nat.succ_lt_succ i.isLt), ← slot]
    exact words i spill
  · have fromReg (n : Nat) (start : 1 ≤ n) (fits : n ≤ 87) (rawReg : RhoLayout.dst n ≠ 10)
        (notTmp : RhoLayout.dst n ≠ 11) (notRot : RhoLayout.dst n ≠ 27) :
        chosen (RhoLayout.dst n) = (PiView.view index original (offset 0 n)).toUInt32 := by
      rw [selected.2 _ rawReg notTmp notRot, raw n start fits rawReg, seen _ (Nat.lt_succ_of_le fits)]
    exact ⟨fromReg 48 (by decide) (by decide) (by decide) (by decide) (by decide),
      fromReg 49 (by decide) (by decide) (by decide) (by decide) (by decide),
      fromReg 86 (by decide) (by decide) (by decide) (by decide) (by decide),
      fromReg 87 (by decide) (by decide) (by decide) (by decide) (by decide)⟩

theorem swept (index : Lane) (top : UInt32) (initial loaded : RV32Memory.Machine) (chosen : Frame.Regs)
    (selected : PiDispatch.Selected index loaded.cpu.regs chosen) (spEq : chosen 2 = top)
    (first : RV32Word.load initial.data (top + 368) = (initial.data (Wipe.base + offset index 0)).toUInt32)
    (good : RhoMemory.Good top initial.data loaded.data)
    (exactState : loaded = RhoSweep.result index top initial 87) :
    Ready index top initial.data (PiGate.registers (PiIndex.registers chosen))
      (PiGate.saved chosen loaded.data) := by
  apply assemble index top initial.data loaded chosen selected spEq (good.2.2.1.trans first)
  · rw [exactState]
    exact fun i spill => RhoValues.word index top initial 87 (by decide) i i.isLt spill
  · rw [exactState]
    exact RhoValues.register index top initial 87

end LeanKey.Machine.PiWindow

#print axioms LeanKey.Machine.PiWindow.assemble
#print axioms LeanKey.Machine.PiWindow.swept
