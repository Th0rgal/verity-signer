import verification.RV32FullLive
import verification.RV32FullPack

set_option autoImplicit false

namespace LeanKey.Machine.FullCombine

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast FullEntry

structure Input (block : Fin 5) (lane : UInt32) (buf : Buf) (regs : Frame.Regs) (data : RV32Memory.Bytes) : Prop where
  rep : Frame.Represents data buf
  stack : regs 2 = top
  ptr : regs 18 = Wipe.base + (LeafFinal.src.off + FullEntry.position block lane)
  last : regs 19 = LoopWindow.lastAddr lane
  src : regs 21 = LeafFinal.src.off + FullEntry.position block lane
  pos : regs 23 = FullEntry.position block lane
  state0 : regs 20 = (LaneDispatch.bytes buf lane 0).toUInt32
  state1 : regs 27 = (LaneDispatch.bytes buf lane 1).toUInt32
  state2 : regs 26 = (LaneDispatch.bytes buf lane 2).toUInt32
  frame : FullLive.Slots block lane buf data
  live : FullPack.Live regs (FullBounds.byte block lane buf)
  saved : FullPack.Slots (FullPack.word regs data) (FullBounds.byte block lane buf)

structure Output (block : Fin 5) (lane : UInt32) (buf : Buf) (regs : Frame.Regs) (data : RV32Memory.Bytes) : Prop where
  stack : regs 2 = top
  ptr : regs 18 = Wipe.base + (LeafFinal.src.off + FullEntry.position block lane)
  last : regs 19 = LoopWindow.lastAddr lane
  src : regs 21 = LeafFinal.src.off + FullEntry.position block lane
  remaining : regs 20 = 120 - 8 * (lane - 1)
  delta : regs 27 = FullEntry.position block lane - LeafFinal.src.len
  state : LoopXorValue.StateBytes regs (FullPack.word regs data) buf lane
  joined : LoopXorValue.joined regs = lw buf LeafFinal.src 1 false (WholeRead.offset block) lane

theorem pack {fetch : Fetch} (code : FullPack.Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {block : Fin 5} {lane : UInt32} (active : lane < 17) {buf : Buf} {regs : Frame.Regs} {data : RV32Memory.Bytes}
    (input : Input block lane buf regs data) :
    RV32Memory.run fetch LeafSeed.inner 38 ⟨⟨0x60064d4e, regs⟩, data⟩ =
      some ⟨⟨0x6006485c, FullPack.result regs data⟩, data⟩ ∧ Output block lane buf (FullPack.result regs data) data := by
  have access : FullPack.Access LeafSeed.inner (regs 2) := by
    rw [input.stack]
    simp only [FullPack.Access, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel
  have inside : FullEntry.position block lane + 15 < LeafFinal.src.len := FullBounds.inside block active 7
  obtain ⟨_, bound, can, value⟩ := RegionValue.read LeafSeed.region.1 input.rep LeafFinal.src rfl inside
  have address : FullPack.address regs data = Wipe.base + (FullEntry.position block lane + 15 + LeafFinal.src.off) := by
    rw [FullPack.address, FullPack.word, input.stack, input.frame.start, UInt32.add_zero, input.ptr,
      UInt32.add_assoc, UInt32.add_assoc, UInt32.add_comm LeafFinal.src.off]
  have last : data (FullPack.address regs data) = FullBounds.byte block lane buf 7 := by
    rw [address, value, show (15 : UInt32) = 8 + (7 : Fin 8).val.toUInt32 by rfl, FullBounds.index]; rfl
  have ran := FullPack.run code runtime LeafSeed.inner regs data access
    (by rw [input.pos, FullPack.word, input.stack, input.frame.len]; exact inside)
    (by rw [FullPack.word, input.stack, input.frame.start, UInt32.zero_add, input.src, UInt32.add_assoc,
          UInt32.add_comm LeafFinal.src.off]; exact bound) (by rw [address]; exact can)
  obtain ⟨sp, ptr, target, src, _, remaining, delta, _⟩ := FullPack.after regs data
  rw [FullPack.word, input.stack, input.frame.remaining] at remaining
  rw [FullPack.word, input.stack, input.frame.delta] at delta
  refine ⟨ran, sp.trans input.stack, ptr.trans input.ptr, target.trans input.last, src.trans input.src,
    remaining, delta, FullPack.stateBytes ?_, (FullPack.joined input.live input.saved last).trans ?_⟩
  · unfold LoopXorValue.StateBytes FullPack.word
    rw [input.stack]
    exact ⟨input.state0, input.state1, input.state2, input.frame.state3, input.frame.state4,
      input.frame.state5, input.frame.state6, input.frame.state7⟩
  · exact Padding.pack buf LeafFinal.src 1 false (WholeRead.offset block) lane

end LeanKey.Machine.FullCombine

#print axioms LeanKey.Machine.FullCombine.pack
