import verification.RV32Iota
import verification.RV32ThetaKeep
import verification.RV32ChiKeep

set_option autoImplicit false

namespace LeanKey.Machine.FirstRound

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast RoundsStack

def resume (current : Buf) := LaneResume.afterPermute (roundsF current 1)

def Linked (regs : Frame.Regs) (input : Buf) (final : Machine) :=
  Iota.Exit (sp regs) 0 (chiF (trp (RoundsStart.absorbed input) 0) 0) final ∧
    resume (LaneResume.snapshot final.data) = keygenF input

theorem slots {top : UInt32} {before after : RV32Memory.Bytes} (saved : ThetaKeep.Slots top before)
    (kept : RoundKeep.Kept top before after) : IotaDispatch.Slots top 0 after := by
  unfold RoundKeep.Kept at kept
  simp (disch := decide) only [IotaDispatch.Slots, kept]
  exact saved

theorem advance {fetch rom : Fetch} (piCode : PiSweep.Code fetch rom) (head : ChiHead.Code fetch)
    (write : ChiHeadStores.Code fetch) (chiCode : ChiSweep.Code fetch)
    (iotaCode : IotaDispatch.Code fetch rom) (stores : IotaStores.Code fetch)
    {allowed : Writable} (safe : RhoTable.Protected allowed) (constants : IotaTable.Protected allowed)
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : Stack allowed regs)
    {input : Buf} {mid : Machine} (ready : ThetaWrite.Ready regs input mid) :
    ∃ steps final, mappedRun fetch rom allowed steps mid = some final ∧ Linked regs input final := by
  obtain ⟨cost, permuted, piRun, advanced, piKept⟩ := PiSweep.advanceKept piCode safe permits stack ready
  obtain ⟨mixed, chiRun, chiKept, exit, spills, keygen⟩ := ChiKeep.advance head write chiCode permits stack advanced
  have preserved := slots (ThetaKeep.slots stack ready) (RoundKeep.trans piKept chiKept)
  obtain ⟨steps, final, iotaRun, result, _⟩ := Iota.refines iotaCode stores constants permits stack 0
    exit spills preserved
  have prior := (mapped_append piRun 9506).trans (lift_mapped chiRun rom)
  refine ⟨_, final, (mapped_append prior steps).trans iotaRun, ?_, ?_⟩
  · rw [trp, dite_eq_left (by decide)]
    exact result
  · rw [LaneResume.recover exit.2.2.2.2] at keygen
    rw [LaneResume.recover result.2.2.2.2.2]
    exact keygen

end LeanKey.Machine.FirstRound

#print axioms LeanKey.Machine.FirstRound.slots
#print axioms LeanKey.Machine.FirstRound.advance
