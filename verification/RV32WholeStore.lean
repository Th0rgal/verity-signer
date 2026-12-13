import verification.RV32WholeLane
import verification.RV32WriteLane

set_option autoImplicit false

namespace LeanKey.Machine.WholeStore

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

theorem pointers (regs : Frame.Regs) (data : RV32Memory.Bytes) (buf : Buf)
    (live : Frame.Regs) (stack : live 2 = XorFrame.sp regs) :
    LanePointers.Saved (InputGate.saved live (WholeState.saved regs data buf)) (XorFrame.sp regs) := by
  simp (disch := decide +kernel) only [LanePointers.Saved, InputGate.saved, stack, XorFrame.load_other]
  simp only [WholeState.saved, LaneSweep.parts, List.foldl_cons, List.foldl_nil, LaneSweep.write, LaneSweep.extra]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := decide +kernel) only [WholeState.firstData, LaneLoad.saved, XorFrame.load_other,
      RV32Word.load_store, UInt32.zero_add, UInt32.add_zero]

def updated (block : Fin 5) (buf : Buf) :=
  st buf 0 (ld buf 0 (by decide) ^^^ lw buf LeafFinal.src 1 false (WholeRead.offset block) 0) (by decide)

structure Stored (block : Fin 5) (origin : Machine) (buf : Buf) (final : Machine) : Prop where
  pc : final.cpu.pc = 0x60064760
  rep : Frame.Represents final.data (updated block buf)
  prior : ∃ mid, WholeLane.Computed block origin buf mid ∧ final.cpu.regs = WriteLane.result mid.cpu.regs ∧
    final.data = StoreValue.written mid.data (mid.cpu.regs 8) (mid.cpu.regs 22)

theorem advance {fetch : Fetch} (code : WriteLane.Code fetch) (shifts : WriteShifts.Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {block : Fin 5} {origin mid : Machine} {buf : Buf}
    (args : WholeCall.Args origin.cpu.regs (WholeRead.offset block)) (stack : origin.cpu.regs 2 = 0x611fff30)
    (computed : WholeLane.Computed block origin buf mid) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam 86 mid = some final ∧ Stored block origin buf final := by
  have saved := pointers origin.cpu.regs origin.data buf _ (WholeHead.flow args buf).stack
  rw [← computed.mem, XorFrame.sp, stack] at saved
  have apart : LaneSweep.Apart 0x611ffe80 := by
    intro off small
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_add]
    change off.toNat < 176 at small
    simp only [Wipe.limit, UInt32.reduceToNat]; omega
  have access : WriteStep.Access Frame.sampleRam 0x611ffe80 := by unfold WriteStep.Access; decide +kernel
  have ran := WriteLane.run code shifts runtime Frame.stack_witness.2.2.1 apart access saved mid.cpu.regs computed.top
  rw [← computed.pc] at ran
  have rep := StoreValue.refines computed.rep (mid.cpu.regs 8) (mid.cpu.regs 22)
  rw [computed.value] at rep
  exact ⟨_, ran, rfl, rep, mid, computed, rfl, rfl⟩

def Reached (regs : Frame.Regs) (input : Buf) (final : Machine) :=
  ∃ origin caller, WholeCall.Ready regs input origin ∧ LeafFinal.Entered regs input caller ∧
    origin.data = SpongeClear.cleared caller.cpu.regs caller.data ∧
    Stored 0 origin (zeroF (LaneResume.snapshot caller.data) 0) final

theorem first {fetch : Fetch} (lane : WholeLane.Code fetch) (code : WriteLane.Code fetch)
    (shifts : WriteShifts.Code fetch) {regs input mid} (ready : WholeHead.Reached regs input mid) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam 257 mid = some final ∧ Reached regs input final := by
  obtain ⟨origin, caller, entry, hash, mem, read⟩ := ready
  obtain ⟨combined, body, computed⟩ := WholeLane.advance lane entry.args entry.stack read
  obtain ⟨final, stores, stored⟩ := advance code shifts lane.runtime entry.args entry.stack computed
  exact ⟨final, (RV32Memory.run_append body 86).trans stores, origin, caller, entry, hash, mem, stored⟩

end LeanKey.Machine.WholeStore

#print axioms LeanKey.Machine.WholeStore.pointers
#print axioms LeanKey.Machine.WholeStore.advance
#print axioms LeanKey.Machine.WholeStore.first
