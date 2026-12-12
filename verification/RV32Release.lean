import verification.RV32Seal
import verification.RV32CryptoReturn

set_option autoImplicit false

namespace LeanKey.Machine

open LeanNative LeanNative.RV32Leaf LeanKey.Fast _root_.Spec.Fast

theorem Frame.ABI.trans {before middle last : Frame.Regs} (first : Frame.ABI before middle)
    (second : Frame.ABI middle last) : Frame.ABI before last :=
  ⟨second.1.trans first.1, second.2.1.trans first.2.1, second.2.2.1.trans first.2.2.1,
    first.2.2.2.trans second.2.2.2⟩

def ReleasedArena (output : Buf) := if load output 646 ≠ 0 then refuseDemo output else sealReply output

theorem release {fetch : Fetch} (code : CryptoReturn.Layout fetch) (cleanup : Seal.Layout fetch)
    (allowed : RV32Memory.Writable) (permits : Wipe.Permits allowed)
    (regs current : Frame.Regs) (data : RV32Memory.Bytes)
    (access : SealFrame.Accessible allowed regs) (apart : SealFrame.Separate regs)
    (ready : CryptoReturn.Ready regs current data) (output : Buf) (rep : Frame.Represents data output) :
    ∃ final, RV32Memory.run fetch allowed (if load output 646 ≠ 0 then 720932 else 769519)
      ⟨⟨SignCall.link, current⟩, data⟩ = some final ∧
      final.cpu.pc = regs 1 &&& 0xfffffffe ∧ final.cpu.regs 10 = Wipe.base ∧
      Frame.ABI regs final.cpu.regs ∧ Frame.Represents final.data (ReleasedArena output) := by
  have separate : FinishFrame.Separate regs := fun offset lo hi =>
    apart offset (UInt32.le_trans (by decide : (8 : UInt32) ≤ 12) lo) hi
  obtain ⟨⟨⟨pc, middle⟩, memory⟩, ran, result⟩ := CryptoReturn.resume code allowed permits regs current
    data access.1 separate ready output rep true
  unfold ReleasedArena
  by_cases clean : load output 646 = 0
  · simp only [clean, ne_eq, not_true_eq_false, ↓reduceIte, CryptoReturn.Next] at ran result ⊢
    obtain ⟨same, ptr, target, abi⟩ := result
    subst pc memory
    have stack : SealFrame.sp middle = SealFrame.sp regs := by
      unfold SealFrame.sp FinishFrame.sp; rw [abi.2.2.2 2 (.inl rfl)]
    have writable : SealFrame.Accessible allowed middle := by
      unfold SealFrame.Accessible FinishFrame.Accessible SealFrame.sp
      rw [show FinishFrame.sp middle = FinishFrame.sp regs from stack]; exact access
    have safe : SealFrame.Separate middle := by
      unfold SealFrame.Separate; rw [stack]; exact apart
    obtain ⟨last, done, arg, stable, represented⟩ := Seal.refines cleanup allowed permits middle data
      writable safe output rep ptr
    have flag : SealBody.flag (SealFrame.saved middle data) = 0 := by
      rw [SealBody.flag, SealFrame.saved_below middle data safe _ (by decide)]
      exact (rep 646 (by decide)).trans ((load_at output 646 (by decide)).symm.trans clean)
    have count : SealBody.cost (SealFrame.saved middle data) = 769480 := by
      unfold SealBody.cost SealBody.start SealMiddle.start
      rw [flag]; decide +kernel
    rw [count] at done
    have allSteps := (RV32Memory.run_append ran (7 + 769480 + 10)).trans done
    simp only [CryptoReturn.link, ↓reduceIte, Nat.reduceAdd] at allSteps
    refine ⟨_, allSteps,
      congrArg (· &&& 0xfffffffe) abi.1, arg, abi.trans stable, ?_⟩
    simpa only using represented
  · simp only [clean, ne_eq, not_false_eq_true, ↓reduceIte, CryptoReturn.link] at ran result ⊢
    exact ⟨_, ran, result.1, result.2.1, result.2.2.1, result.2.2.2.2⟩

end LeanKey.Machine

#print axioms LeanKey.Machine.release
