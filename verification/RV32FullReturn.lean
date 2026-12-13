import verification.RV32FullLoop
import verification.RV32LoopReturn
import verification.RV32RoundsExit

set_option autoImplicit false

namespace LeanKey.Machine.FullReturn

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast FullEntry

theorem kept {block : Fin 5} {origin mid : Machine} {buf : Buf}
    (args : WholeCall.Args origin.cpu.regs (WholeRead.offset block)) (stack : origin.cpu.regs 2 = 0x611fff30)
    (stored : WholeStore.Stored block origin buf mid) :
    LoopFrame.Kept top (XorFrame.saved origin.cpu.regs origin.data)
      (LoopSetup.saved (LoopGate.registers mid.cpu.regs mid.data) mid.data) := by
  obtain ⟨prior, computed, writes, written⟩ := stored.prior
  have sp : LoopGate.registers mid.cpu.regs mid.data 2 = top := by
    change mid.cpu.regs 2 = top; rw [writes]; exact computed.top
  have start : XorFrame.sp origin.cpu.regs = top := by rw [XorFrame.sp, stack]; rfl
  have flow := WholeHead.flow args buf
  intro slot lo hi
  rw [LoopSetup.saved, sp, XorFrame.load_other _ _ _ _ _ (LoopFrame.separate lo hi (by decide)), written]
  simp (disch := decide) only [StoreValue.written, LoopSlots.put_word apart hi]
  rw [computed.mem]
  simp (disch := decide) only [InputGate.saved, flow.stack, start, WholeState.saved, LaneSweep.parts,
    List.foldl_cons, List.foldl_nil, LaneSweep.write, LaneSweep.extra, WholeState.firstData, LaneLoad.saved,
    FirstLane.spilled, XorSetup.saved, XorFrame.pushed, ↓reduceIte,
    XorFrame.load_other _ _ _ _ _ (LoopFrame.separate lo hi _)]

structure Returned (origin : Machine) (output : Buf) (final : Machine) : Prop where
  pc : final.cpu.pc = 0x600657ae
  stack : final.cpu.regs 2 = 0x611fff30
  ptr : final.cpu.regs 10 = Wipe.base
  restored : RoundsExit.Restored final.cpu.regs origin.cpu.regs
  rep : Frame.Represents final.data output

theorem restored {caller live : Frame.Regs} {before after : RV32Memory.Bytes}
    (frame : XorFrame.Intact caller before) (start : XorFrame.sp caller = top) (sp : live 2 = top)
    (preserve : LoopFrame.Kept top before after) : RoundsExit.Restored (LoopReturn.registers live after) caller := by
  unfold LoopFrame.Kept at preserve
  simpa (disch := decide) [XorFrame.Intact, start, RoundsExit.Restored, LoopReturn.registers,
    LoopReturn.restored, sp, preserve] using frame

theorem advance {fetch : Fetch} (gate : LoopGate.Code fetch) (setup : LoopSetup.Code fetch)
    (code : FullLoop.Code fetch) (ret : LoopReturn.Code fetch) {block : Fin 5} {origin mid : Machine} {buf : Buf}
    (args : WholeCall.Args origin.cpu.regs (WholeRead.offset block)) (stack : origin.cpu.regs 2 = 0x611fff30)
    (stored : WholeStore.Stored block origin buf mid) :
    ∃ final, RV32Memory.run fetch LeafSeed.inner 5935 mid = some final ∧
      Returned origin (xorLanes LeafFinal.src 1 false (WholeRead.offset block) buf 0) final := by
  obtain ⟨start, enter, ready, memory⟩ := FullEntry.advance gate setup args stack stored
  obtain ⟨exit, loopRun, ⟨pc, rep, sp, base⟩, saved⟩ := FullLoop.refines code (by decide) (by decide) ready
  rw [memory] at saved
  have preserve := LoopFrame.trans (kept args stack stored) saved
  have frame := XorFrame.saved_intact origin.cpu.regs origin.data
  have startTop : XorFrame.sp origin.cpu.regs = top := by rw [XorFrame.sp, stack]; rfl
  unfold XorFrame.Intact at frame
  rw [startTop] at frame
  have link : RV32Word.load exit.data (top + 172) = 0x600657ae :=
    (preserve _ (by decide) (by decide)).trans (frame.1.trans args.1)
  have epilogue := LoopReturn.run ret LeafSeed.inner exit.cpu.regs exit.data (by
    rw [sp]; simp only [LoopReturn.Access, LoopReturn.reloads, RV32Block.Permits, true_and, and_true]; decide +kernel)
  rw [← pc, sp, link] at epilogue
  have through := (RV32Memory.run_append enter _).trans loopRun
  refine ⟨_, (RV32Memory.run_append through 17).trans epilogue, rfl, ?_, ?_, ?_, ?_⟩
  · exact congrArg (· + 176) sp
  · change RV32Word.load exit.data (exit.cpu.regs 2 + 44) = _; rw [sp, base]
  · exact restored (XorFrame.saved_intact _ _) startTop sp preserve
  · rw [xorLanes, dite_eq_left (by decide)]; exact rep

end LeanKey.Machine.FullReturn

#print axioms LeanKey.Machine.FullReturn.kept
#print axioms LeanKey.Machine.FullReturn.restored
#print axioms LeanKey.Machine.FullReturn.advance
