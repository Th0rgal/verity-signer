import verification.RV32Authorized
import verification.RV32Reject

set_option autoImplicit false

namespace LeanKey.Machine.Reject

open LeanNative LeanNative.RV32Leaf LeanKey.Fast LeanKey.Fast.Journal LeanKey.Upstream
open _root_.Spec.Fast

theorem kept_after {before middle last : Frame.Regs} (kept : Message.Kept before middle)
    (stable : Preserved middle last) : Message.Kept before last := by
  intro reg member
  refine (stable reg ?_).trans (kept reg member)
  rcases member with gp | tp | ⟨lo, hi⟩
  · exact .inr (.inl gp)
  · exact .inr (.inr (.inl tp))
  · exact .inr (.inr (.inr ⟨Fin.le_trans (by decide : (18 : Reg) ≤ 20) lo, hi⟩))

theorem exit_of_denied (input : Buf) (length pressed charged persisted : UInt32)
    (denied : Message.destination input length pressed charged persisted ≠ 0x60073ec4) :
    Exit (Message.destination input length pressed charged persisted) := by
  unfold Message.destination Ticket.nextPC at *
  split <;> rename_i scalar
  · split <;> rename_i matched
    · split <;> rename_i same
      · simp [scalar, matched, same] at denied
      · exact .inr (.inr rfl)
    · exact .inr (.inl rfl)
  · exact .inl rfl

def spilled (regs : Frame.Regs) (data : RV32Memory.Bytes) :=
  if coherent (regs 13) (regs 14) then FinishFrame.saved regs (Frame.saved regs data)
  else Frame.saved regs data

theorem returned {fetch : Fetch} (code : Message.Layout fetch) (layout : Layout fetch)
    (allowed : RV32Memory.Writable) (permits : Wipe.Permits allowed)
    (regs : Frame.Regs) (data : RV32Memory.Bytes)
    (access : Frame.Accessible allowed regs) (apart : Frame.Separate regs)
    (deeper : FinishFrame.Accessible allowed regs) (separate : FinishFrame.Separate regs)
    (input : Buf) (represented : Frame.Represents data input) (ptr : regs 10 = Wipe.base)
    (denied : ¬ Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16)) :
    ∃ steps final, RV32Memory.run fetch allowed steps ⟨⟨Frame.entry, regs⟩, data⟩ =
      some ⟨⟨regs 1 &&& 0xfffffffe, final⟩, Wipe.refused (spilled regs data)⟩ ∧
      final 10 = Wipe.base ∧ Frame.ABI regs final ∧
      ∀ pos, pos < arena → Wipe.refused (spilled regs data) (Wipe.base + UInt32.ofNat pos) = visibleByte none pos := by
  cases valid : coherent (regs 13) (regs 14) with
  | false =>
    obtain ⟨last, ran, result, abi⟩ := Frame.refusal code.frame allowed regs data access apart permits ptr valid
    simp only [spilled, valid, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, last, ran, result, abi, refusal_visible _⟩
  | true =>
    obtain ⟨steps, ⟨⟨pc, middle⟩, memory⟩, ran, target, authorized, stack, savedPtr, _, saved, kept⟩ :=
      Message.checked code allowed permits regs data access apart deeper separate input represented ptr valid
    dsimp only at target saved
    subst pc memory
    have exit := exit_of_denied input (regs 11) (regs 12) (recover (regs 13) (regs 14))
      (acknowledge standardLimit (regs 13) (regs 14) (regs 15) (regs 16))
      (fun accepted => denied (authorized.mp accepted))
    obtain ⟨more, last, wiped, result, stable⟩ := wipe layout code.frame.wipe.runtime allowed permits _ exit
      middle (FinishFrame.saved regs (Frame.saved regs data)) savedPtr
    have pop := FinishFrame.pop layout.restore regs last _ allowed deeper
      (FinishFrame.intact_refused regs (Frame.saved regs data) separate) ((stable 2 (.inl rfl)).trans stack)
    have abi : Frame.ABI regs (FinishFrame.restored regs last) := by
      exact ⟨rfl, rfl, rfl, FinishFrame.restored_preserved regs last (kept_after kept stable)⟩
    simp only [spilled, valid, ↓reduceIte]
    exact ⟨steps + (more + 7), FinishFrame.restored regs last,
      (RV32Memory.run_append ran (more + 7)).trans ((RV32Memory.run_append wiped 7).trans pop),
      result, abi, refusal_visible _⟩

end LeanKey.Machine.Reject

#print axioms LeanKey.Machine.Reject.exit_of_denied
#print axioms LeanKey.Machine.Reject.returned
