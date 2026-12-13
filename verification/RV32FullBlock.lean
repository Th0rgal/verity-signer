import verification.RV32FullReturn
import verification.RV32WholeResume

set_option autoImplicit false

namespace LeanKey.Machine.FullBlock

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

structure Code (fetch : Fetch) : Prop where
  state : WholeState.Code fetch
  input : InputGate.Code fetch
  head : WholeHead.Code fetch
  load : WholeRead.Code fetch 0
  lane : WholeLane.Code fetch
  write : WriteLane.Code fetch
  shifts : WriteShifts.Code fetch
  gate : LoopGate.Code fetch
  setup : LoopSetup.Code fetch
  loop : FullLoop.Code fetch
  ret : LoopReturn.Code fetch

structure Ready (region : Region) (block : Fin 5) (buf : Buf) (origin : Machine) : Prop where
  pc : origin.cpu.pc = 0x600640ee
  args : WholeCall.Args origin.cpu.regs (WholeRead.offset block)
  stack : origin.cpu.regs 2 = 0x611fff30
  rep : Frame.Represents origin.data buf
  counter : WholeResume.Counter block origin.cpu.regs
  tag : origin.cpu.regs 20 = 1
  src : origin.cpu.regs 21 = LeafFinal.src.off
  dst : origin.cpu.regs 18 = region.off
  len : origin.cpu.regs 24 = region.len

def mixed (block : Fin 5) (buf : Buf) := xorLanes LeafFinal.src 1 false (WholeRead.offset block) buf 0

theorem run {fetch : Fetch} (code : Code fetch) {region : Region} {block : Fin 5} {buf : Buf} {origin : Machine}
    (ready : Ready region block buf origin) :
    ∃ final, RV32Memory.run fetch LeafSeed.inner 6349 origin = some final ∧
      FullReturn.Returned origin (mixed block buf) final := by
  obtain ⟨mid, start, read⟩ := WholeHead.advance code.state code.input code.head code.load code.lane.runtime
    (block := block) ready.pc ready.args ready.stack ready.rep
  obtain ⟨combined, body, computed⟩ := WholeLane.advance code.lane ready.args ready.stack read
  obtain ⟨stored, stores, written⟩ := WholeStore.advance code.write code.shifts code.lane.runtime
    ready.args ready.stack computed
  obtain ⟨final, rest, returned⟩ := FullReturn.advance code.gate code.setup code.loop code.ret
    ready.args ready.stack written
  have first := (RV32Memory.run_append start 171).trans body
  have lane := (RV32Memory.run_append first 86).trans stores
  exact ⟨final, (RV32Memory.run_append lane 5935).trans rest, returned⟩

abbrev Space (rom : Fetch) := SqueezeRestart.Space rom LeafSeed.inner (SqueezeSpace.narrow 0x611ffe80)
  LeafSeed.layoutRegs

structure Permuted (region : Region) (block : Fin 5) (buf : Buf) (final : Machine) : Prop where
  returned : WholeResume.Returned block final
  stack : final.cpu.regs 2 = 0x611fff30
  dst : final.cpu.regs 18 = region.off
  len : final.cpu.regs 24 = region.len
  rep : Frame.Represents final.data (permute (mixed block buf))

theorem advance {fetch rom : Fetch} (code : Code fetch) (call : WholeResume.RoundsCode fetch)
    (rounds : SqueezeRestart.Code fetch rom) (space : Space rom)
    {region : Region} {block : Fin 5} {buf : Buf} {origin : Machine} (ready : Ready region block buf origin) :
    ∃ steps final, mappedRun fetch rom LeafSeed.inner steps origin = some final ∧ Permuted region block buf final := by
  obtain ⟨mid, start, done⟩ := run code ready
  have jump := WholeResume.roundsRun call LeafSeed.inner mid.cpu.regs mid.data
  rw [← done.pc] at jump
  let caller := WholeResume.roundsRegs mid.cpu.regs
  have stack : caller 2 = LaneDispatch.sp LeafSeed.layoutRegs + 176 := done.stack
  obtain ⟨steps, final, body, returned, _⟩ := SqueezePermute.run rounds.push rounds.setup rounds.rounds rounds.pop
    space.safe space.constants space.permits space.inner caller mid.data (mixed block buf) done.ptr rfl done.rep
    stack (by rw [stack]; exact space.outside)
  have first := (RV32Memory.run_append start 3).trans jump
  have ran := (mapped_append (lift_mapped first rom) steps).trans (mappedRun_widen space.subset space.protectedBytes body)
  obtain ⟨pc, ptr, sp, restored, rep⟩ := returned
  rw [show caller 1 = 0x600657b8 from rfl, show (0x600657b8 : UInt32) &&& 0xfffffffe = 0x600657b8 by decide] at pc
  obtain ⟨_, rest, pos, dst, _, tag, src, len, threshold, output, _⟩ := restored
  obtain ⟨_, r8, r9, r18, _, r20, r21, r22, r23, r24, _⟩ := done.restored
  refine ⟨_, final, ran, ⟨⟨rest.trans (r8.trans ready.counter.rest), pos.trans (r9.trans ready.counter.pos),
    len.trans (r22.trans ready.counter.len), threshold.trans (r23.trans ready.counter.threshold)⟩,
    pc, ptr, tag.trans (r20.trans ready.tag), src.trans (r21.trans ready.src)⟩, sp.trans done.stack,
    dst.trans (r18.trans ready.dst), output.trans (r24.trans ready.len), rep⟩

end LeanKey.Machine.FullBlock

#print axioms LeanKey.Machine.FullBlock.run
#print axioms LeanKey.Machine.FullBlock.advance
