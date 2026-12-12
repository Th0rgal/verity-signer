import verification.RV32Denied
import verification.RV32KeygenCall

set_option autoImplicit false

namespace LeanKey.Machine

open LeanNative LeanNative.RV32Leaf LeanKey.Fast LeanKey.Fast.Journal LeanKey.Upstream
open _root_.Spec.Fast _root_.Spec.Fast.Journal

def KeygenEntry (regs : Frame.Regs) (data : RV32Memory.Bytes) (input : Buf)
    (final : RV32Memory.Machine) : Prop :=
  final.cpu.pc = KeygenCall.target ∧ final.cpu.regs 1 = KeygenCall.link ∧
  final.cpu.regs 10 = Wipe.base ∧ final.cpu.regs 8 = Wipe.base ∧
  final.cpu.regs 2 = FinishFrame.sp regs ∧ Message.Kept regs final.cpu.regs ∧
  final.data = FinishFrame.saved regs (Frame.saved regs data) ∧ Frame.Represents final.data input

def RefusalReturn (regs : Frame.Regs) (data : RV32Memory.Bytes) (final : RV32Memory.Machine) : Prop :=
  final.cpu.pc = regs 1 &&& 0xfffffffe ∧ final.cpu.regs 10 = Wipe.base ∧ Frame.ABI regs final.cpu.regs ∧
  final.data = Wipe.refused (Reject.spilled regs data) ∧
  ∀ pos, pos < arena → final.data (Wipe.base + UInt32.ofNat pos) = visibleByte none pos

theorem decision {fetch : Fetch} (code : Message.Layout fetch) (reject : Reject.Layout fetch)
    (call : Loaded fetch KeygenCall.entry KeygenCall.image)
    (allowed : RV32Memory.Writable) (permits : Wipe.Permits allowed)
    (regs : Frame.Regs) (data : RV32Memory.Bytes)
    (access : Frame.Accessible allowed regs) (apart : Frame.Separate regs)
    (deeper : FinishFrame.Accessible allowed regs) (separate : FinishFrame.Separate regs)
    (input : Buf) (represented : Frame.Represents data input) (ptr : regs 10 = Wipe.base) :
    ∃ steps final, RV32Memory.run fetch allowed steps ⟨⟨Frame.entry, regs⟩, data⟩ = some final ∧
      (Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        KeygenEntry regs data input final ∨
       ¬ Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        RefusalReturn regs data final) := by
  have policy := enters_iff input (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16)
  cases request : enters input (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) with
  | false =>
    have denied := mt policy.mpr (by rw [request]; decide)
    obtain ⟨steps, last, ran, result, abi, visible⟩ := Reject.returned code reject allowed permits
      regs data access apart deeper separate input represented ptr denied
    exact ⟨steps, _, ran, .inr ⟨denied, rfl, result, abi, rfl, visible⟩⟩
  | true =>
    have accepted := policy.mp request
    have valid := (coherent_iff (regs 13, regs 14)).mpr accepted.1
    obtain ⟨steps, ⟨⟨pc, middle⟩, memory⟩, ran, _, authorized, stack, _, intact, saved, kept⟩ :=
      Message.checked code allowed permits regs data access apart deeper separate input represented ptr valid
    have entry : pc = KeygenCall.entry := authorized.mpr accepted
    subst pc
    obtain ⟨last, jumped, link, arg, base, stable⟩ := KeygenCall.call call middle
    refine ⟨steps + 5, _, (RV32Memory.run_append ran 5).trans (RV32Memory.lift_run jumped allowed memory),
      .inl ⟨accepted, rfl, link, arg, base, (stable 2 (.inl rfl)).trans stack, ?_, saved, intact⟩⟩
    exact Reject.kept_after kept stable

end LeanKey.Machine

#print axioms LeanKey.Machine.decision
