import verification.RV32CheckedAdmission
import verification.RV32Message

set_option autoImplicit false

namespace LeanKey.Machine.Message

open LeanNative LeanNative.RV32Leaf LeanKey.Fast LeanKey.Fast.Journal LeanKey.Upstream
open _root_.Spec.Fast _root_.Spec.Fast.Journal

def destination (input : Buf) (length pressed charged persisted : UInt32) : UInt32 :=
  if length = 36 ∧ pressed = 1 ∧ charged < 340000 then
    if matchesDemo input 0 then Ticket.nextPC charged persisted else reject
  else 0x60073f26

theorem authorized_iff (input : Buf) (length pressed : UInt32) (before after : Slots)
    (valid : coherent before.1 before.2 = true) :
    destination input length pressed (recover before.1 before.2) (ack standardLimit before after) = 0x60073ec4 ↔
      Authorized (bytesAt input 500 36) length pressed before after := by
  rw [← enters_iff, enters, decide_eq_true_eq, prepareDemo, ite_eq_left valid, destination]
  split
  · rename_i admitted
    split
    · rename_i matched
      rw [Ticket.source_connection input length pressed _ _ admitted.1 admitted.2.1 admitted.2.2 matched]
      exact and_congr_left (fun same => by rw [same])
    · rename_i mismatch
      simp [demoTicket, admitted, mismatch, reject]
  · rename_i denied
    simp [demoTicket, denied]

theorem finish {fetch : Fetch} (layout : Layout fetch) (allowed : RV32Memory.Writable)
    (permits : Wipe.Permits allowed) (input : Buf) (length pressed charged persisted : UInt32)
    (regs : Regs) (data : RV32Memory.Bytes) (represented : Frame.Represents data input)
    (ptr : regs 8 = Wipe.base) (high : regs 13 = charged) (acknowledged : regs 14 = persisted) :
    ∃ steps final, RV32Memory.run fetch allowed steps
      ⟨⟨Admission.nextPC length pressed charged, regs⟩, data⟩ =
      some ⟨⟨destination input length pressed charged persisted, final⟩, data⟩ ∧
      final 2 = regs 2 ∧ final 8 = Wipe.base ∧ Kept regs final := by
  unfold Admission.nextPC destination
  split
  case isFalse => exact ⟨0, regs, rfl, rfl, ptr, by proveKept⟩
  obtain ⟨middle, setup, ready, setupKept⟩ := enter layout.setup regs ptr
  obtain ⟨count, pc, last, ran, kept, exit, scanKept⟩ := scan layout.frame.wipe.runtime layout.comparisons
    data allowed permits (regs 2) (regs 13) (regs 14) 36 0 rfl middle ready
  obtain ⟨saved, _, sp, counter, ticket⟩ := kept
  have began := RV32Memory.lift_run setup allowed data
  rcases exit with ⟨ok, all⟩ | ⟨bad, mismatch⟩
  · subst pc
    rw [ite_eq_left ((matches_iff data input represented).mp all)]
    refine ⟨4 + (count + 2), Ticket.updated last, ?_, sp, saved, (setupKept.trans scanKept).trans (by proveKept)⟩
    refine (RV32Memory.run_append began (count + 2)).trans ((RV32Memory.run_append ran 2).trans ?_)
    have tested := Ticket.memory layout.ticket last data allowed
    rw [counter, ticket, high, acknowledged] at tested
    exact tested
  · subst pc
    rw [ite_eq_right (fun matched => mismatch ((matches_iff data input represented).mpr matched))]
    exact ⟨4 + count, last, (RV32Memory.run_append began count).trans ran, sp, saved, setupKept.trans scanKept⟩

theorem checked {fetch : Fetch} (layout : Layout fetch) (allowed : RV32Memory.Writable)
    (permits : Wipe.Permits allowed) (regs : Regs) (data : RV32Memory.Bytes)
    (access : Frame.Accessible allowed regs) (apart : Frame.Separate regs)
    (deeper : FinishFrame.Accessible allowed regs) (separate : FinishFrame.Separate regs)
    (input : Buf) (represented : Frame.Represents data input) (ptr : regs 10 = Wipe.base)
    (valid : coherent (regs 13) (regs 14) = true) :
    ∃ steps final, RV32Memory.run fetch allowed steps ⟨⟨Frame.entry, regs⟩, data⟩ = some final ∧
      final.cpu.pc = destination input (regs 11) (regs 12) (recover (regs 13) (regs 14))
        (acknowledge standardLimit (regs 13) (regs 14) (regs 15) (regs 16)) ∧
      (final.cpu.pc = 0x60073ec4 ↔ Authorized (bytesAt input 500 36) (regs 11) (regs 12)
        (regs 13, regs 14) (regs 15, regs 16)) ∧ final.cpu.regs 2 = FinishFrame.sp regs ∧
      final.cpu.regs 8 = Wipe.base ∧ Frame.Represents final.data input ∧
      final.data = FinishFrame.saved regs (Frame.saved regs data) ∧ Kept regs final.cpu.regs := by
  obtain ⟨⟨⟨pc, middle⟩, memory⟩, ran, target, saved, high, ticket, sp, intact, memorySaved, admissionKept⟩ :=
    Admission.checked layout.frame layout.push layout.scalar allowed regs data access apart deeper separate
      input represented ptr valid
  dsimp only at target
  subst pc
  obtain ⟨steps, last, done, stack, pointer, finishKept⟩ := finish layout allowed permits input (regs 11) (regs 12)
    _ _ middle memory intact saved high ticket
  refine ⟨_, _, (RV32Memory.run_append ran steps).trans done, rfl,
    authorized_iff input _ _ (regs 13, regs 14) (regs 15, regs 16) valid, stack.trans sp, pointer, intact,
    memorySaved, ?_⟩
  refine Kept.trans ?_ finishKept
  apply kept_of_cases
  intro reg member
  simp only [List.mem_cons, List.not_mem_nil] at member
  repeat' first | apply Or.elim member <;> clear member <;> intro member
  all_goals first
    | subst reg; exact admissionKept _ (by decide)
    | contradiction

end LeanKey.Machine.Message

#print axioms LeanKey.Machine.Message.authorized_iff
#print axioms LeanKey.Machine.Message.finish
#print axioms LeanKey.Machine.Message.checked
