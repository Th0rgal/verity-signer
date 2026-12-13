import verification.RV32ResidualEntry
import verification.RV32ResidualLoop

set_option autoImplicit false

namespace LeanKey.Machine.ResidualReturn

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast FullEntry

structure Code (fetch : Fetch) : Prop where
  store : ResidualStore.Code fetch
  gate : LoopGate.Code fetch
  setup : LoopSetup.Code fetch
  loop : Loop.Code fetch
  ret : LoopReturn.Code fetch

def mixed (buf : Buf) := xorLanes LeafFinal.src 1 true 680 buf 0

theorem run {fetch : Fetch} (code : Code fetch) {dst : Region} {origin : Machine} {buf : Buf}
    (entry : FullBlocks.PartialAt dst buf origin) :
    ∃ final, RV32Memory.run fetch LeafSeed.inner 5303 origin = some final ∧
      Absorbed.Returned LeafSeed.layoutRegs dst (mixed buf) final := by
  obtain ⟨mid, start, stored⟩ := ResidualStore.advance code.store entry.toPartial
  obtain ⟨first, enter, ready, memory⟩ := ResidualEntry.advance code.gate code.setup entry.toPartial stored
  obtain ⟨exit, loopRun, ⟨pc, rep, sp, base⟩, saved⟩ := FullLoop.iterate (ResidualLoop.step code.loop)
    (by decide) (by decide) ready
  rw [memory] at saved
  have preserve := LoopFrame.trans (ResidualEntry.kept entry.toPartial stored) saved
  have frame := XorFrame.saved_intact origin.cpu.regs origin.data
  have startTop : XorFrame.sp origin.cpu.regs = top := by rw [XorFrame.sp, entry.stack]; rfl
  have restored := FullReturn.restored frame startTop sp preserve
  unfold XorFrame.Intact at frame
  rw [startTop] at frame
  have link : RV32Word.load exit.data (top + 172) = 0x600657e0 :=
    (preserve _ (by decide) (by decide)).trans (frame.1.trans entry.args.1)
  have epilogue := LoopReturn.run code.ret LeafSeed.inner exit.cpu.regs exit.data (by
    rw [sp]; simp only [LoopReturn.Access, LoopReturn.reloads, RV32Block.Permits, true_and, and_true]; decide +kernel)
  rw [← pc, sp, link] at epilogue
  have through := (RV32Memory.run_append ((RV32Memory.run_append start 14).trans enter) _).trans loopRun
  obtain ⟨ra, _, _, dest, _, _, _, _, _, len, _⟩ := restored
  refine ⟨_, (RV32Memory.run_append through 17).trans epilogue, rfl, ra.trans entry.args.1,
    congrArg (· + 176) sp, ?_, ?_, dest.trans entry.dst, len.trans entry.len⟩
  · change RV32Word.load exit.data (exit.cpu.regs 2 + 44) = _; rw [sp, base]
  · rw [mixed, xorLanes, dite_eq_left (by decide)]; exact rep

theorem advance {fetch rom : Fetch} (code : Code fetch) (call : Loaded fetch RoundsCall.entry RoundsCall.image)
    (rounds : SqueezeRestart.Code fetch rom) {dst : Region} {origin : Machine} {buf : Buf}
    (entry : FullBlocks.PartialAt dst buf origin) :
    ∃ steps final, mappedRun fetch rom LeafSeed.inner steps origin = some final ∧
      Permutation.Linked LeafSeed.layoutRegs dst (mixed buf) final := by
  obtain ⟨done, absorbed, returned⟩ := run code entry
  obtain ⟨next, jump, args⟩ := Absorbed.call call LeafSeed.inner returned
  have called := (RV32Memory.run_append absorbed 3).trans jump
  have layout := LeafSeed.space.1.prior
  obtain ⟨entered, frame, ready⟩ := RoundsEntry.advance rounds.push layout.prior args
  have pushed := (RV32Memory.run_append called 16).trans frame
  obtain ⟨permits, safe, constants, _⟩ := LeafSeed.region
  obtain ⟨cost, final, roundRun, done⟩ := Permutation.advance rounds.setup rounds.rounds rounds.pop
    safe constants permits layout ready
  exact ⟨_, final, (mapped_append (lift_mapped pushed rom) cost).trans roundRun, done⟩

end LeanKey.Machine.ResidualReturn

#print axioms LeanKey.Machine.ResidualReturn.run
#print axioms LeanKey.Machine.ResidualReturn.advance
