import verification.RV32PiTurn

set_option autoImplicit false

namespace LeanKey.Machine.PiSweep

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory RoundsStack RhoPointers LeanKey.Fast

structure Code (fetch rom : Fetch) : Prop where
  runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes
  start : RhoStart.Code fetch
  first : RhoByte.First fetch
  reads : RhoLayout.Code fetch
  switch : RhoSwitch.Code fetch
  cases : RhoCases.Code fetch
  alt : RhoDefault.Code fetch
  table : RhoTable.Table rom
  dest : PiIndex.Code fetch
  gate : PiGate.Code fetch
  block : PiBlock.Code fetch
  select : PiSelect.Code fetch
  rotate : PiRotate.Code fetch
  stores : PiStores.Code fetch
  back : PiBack.Code fetch

def updateLane (buf : Buf) (index : Lane) :=
  st buf (25 + piDst (lane index)) (rotF (theta buf (lane index) (PiView.bound index)) (rhoF (lane index)))
    (piDst_lt _ (PiView.bound index))

def Exit (top : UInt32) (buf : Buf) (final : Machine) :=
  final.cpu.pc = 0x60063910 ∧ PiLoop.Counters top 25 final.cpu.regs ∧ RoundState.Pointers top final.data ∧
    Frame.Represents final.data buf

theorem step {fetch rom : Fetch} (code : Code fetch rom) {allowed : Writable}
    (safe : RhoTable.Protected allowed) (permits : Wipe.Permits allowed)
    {regs : Frame.Regs} (stack : Stack allowed regs) {index : Lane} {buf : Buf} {mid : Machine}
    (entry : PiLoop.Entry (sp regs) index buf mid) :
    ∃ steps final, mappedRun fetch rom allowed steps mid = some final ∧ RoundKeep.Kept (sp regs) mid.data final.data ∧
      final.cpu.pc = (if lane index = 24 then 0x60063910 else 0x60062f34) ∧
      PiLoop.Counters (sp regs) (lane index + 1) final.cpu.regs ∧ RoundState.Pointers (sp regs) final.data ∧
      Frame.Represents final.data (updateLane buf index) := by
  obtain ⟨first, start, keepFirst, loaded⟩ := PiFirst.advanceKept code.start.2 code.first code.runtime permits stack entry
  obtain ⟨count, selected, sweep, keepSweep, chosen⟩ := PiChosen.advanceKept code.reads code.runtime code.switch
    code.cases code.alt code.table safe permits stack loaded
  obtain ⟨packed, pack, keepPack, mixed⟩ := PiPacked.advanceKept code.dest code.gate code.block code.runtime stack chosen
  obtain ⟨cost, rotated, rotate, same, ready⟩ := PiTurn.advanceData code.select code.rotate stack mixed
  obtain ⟨final, store, keepStore, result⟩ := PiSave.advanceKept code.stores code.back code.runtime permits stack ready
  have header := (mapped_append (lift_mapped start rom) count).trans sweep
  have rotatedRun := (RV32Memory.run_append pack cost).trans rotate
  have body := (RV32Memory.run_append rotatedRun 75).trans store
  rw [same] at keepStore
  exact ⟨_, final, (mapped_append header _).trans (lift_mapped body rom),
    RoundKeep.trans keepFirst (RoundKeep.trans keepSweep (RoundKeep.trans keepPack keepStore)), result⟩

theorem refines {fetch rom : Fetch} (code : Code fetch rom) {allowed : Writable}
    (safe : RhoTable.Protected allowed) (permits : Wipe.Permits allowed)
    {regs : Frame.Regs} (stack : Stack allowed regs) {index : Lane} {buf : Buf} {mid : Machine}
    (entry : PiLoop.Entry (sp regs) index buf mid) :
    ∃ steps final, mappedRun fetch rom allowed steps mid = some final ∧ RoundKeep.Kept (sp regs) mid.data final.data ∧
      Exit (sp regs) (trp buf (lane index)) final := by
  obtain ⟨steps, next, ran, keep, pc, counters, slots, rep⟩ := step code safe permits stack entry
  rw [trp, dite_eq_left (PiView.bound index)]
  change ∃ steps final, mappedRun fetch rom allowed steps mid = some final ∧
    RoundKeep.Kept (sp regs) mid.data final.data ∧ Exit (sp regs) (trp (updateLane buf index) (lane index + 1)) final
  by_cases more : index.val + 1 < 24
  · let succ : Lane := ⟨index.val + 1, more⟩
    have inc : lane succ = lane index + 1 := UInt32.ofNat_add (index.val + 1) 1
    have earlier : ∀ i : Lane, i.val + 1 < 24 → lane i ≠ 24 := by decide +kernel
    rw [ite_eq_right (earlier index more)] at pc
    rw [← inc] at counters ⊢
    have subsequent : PiLoop.Entry (sp regs) succ (updateLane buf index) next := ⟨pc, counters, slots, rep⟩
    obtain ⟨remaining, final, rest, tailKeep, done⟩ := refines code safe permits stack subsequent
    exact ⟨_, final, (mapped_append ran remaining).trans rest, RoundKeep.trans keep tailKeep, done⟩
  · have last : ∀ i : Lane, ¬ i.val + 1 < 24 → lane i = 24 := by decide +kernel
    have eq := last index more
    rw [ite_eq_left eq] at pc
    have stop : lane index + 1 = 25 := by rw [eq]; decide
    rw [stop] at counters ⊢
    rw [trp, dite_eq_right (by decide)]
    exact ⟨steps, next, ran, keep, pc, counters, slots, rep⟩
termination_by 24 - index.val
decreasing_by omega

theorem advance {fetch rom : Fetch} (code : Code fetch rom) {allowed : Writable}
    (safe : RhoTable.Protected allowed) (permits : Wipe.Permits allowed)
    {regs : Frame.Regs} (stack : Stack allowed regs) {input : RoundState.Input} {mid : Machine}
    (ready : ThetaWrite.Ready regs input mid) :
    ∃ steps final, mappedRun fetch rom allowed steps mid = some final ∧
      Exit (sp regs) (trp input.buf 0) final ∧ RoundKeep.Kept (sp regs) mid.data final.data := by
  obtain ⟨initial, started, same, entry⟩ := PiLoop.enter (allowed := allowed) code.start.1 ready
  obtain ⟨steps, final, ran, kept, exit⟩ := refines code safe permits stack entry
  rw [same] at kept
  refine ⟨_, final, (mapped_append (lift_mapped started rom) steps).trans ran, ?_, kept⟩
  rw [trp, dite_eq_left (by decide)]
  exact exit

end LeanKey.Machine.PiSweep

#print axioms LeanKey.Machine.PiSweep.step
#print axioms LeanKey.Machine.PiSweep.refines
#print axioms LeanKey.Machine.PiSweep.advance
