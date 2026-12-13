import verification.RV32ResidualZero
import verification.RV32ResidualMask

set_option autoImplicit false
set_option maxRecDepth 3000

namespace LeanKey.Machine.ResidualCombine

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast FullEntry

theorem relative (lane : UInt32) : FullEntry.position .residual lane - LeafFinal.src.len =
    8 * (lane - 1) - ResidualMask.slice.len := by
  rw [FullEntry.position, Phase.offset, UInt32.add_comm 680, UInt32.sub_eq_add_neg _ LeafFinal.src.len,
    UInt32.add_assoc, UInt32.sub_eq_add_neg _ ResidualMask.slice.len,
    show (680 : UInt32) + -LeafFinal.src.len = -ResidualMask.slice.len by decide]

theorem output {lane : UInt32} (active : lane < 17) (positive : 0 < lane)
    {buf : Buf} {regs : Frame.Regs} {data : RV32Memory.Bytes}
    (live : FullLive.Registers .residual lane buf regs)
    (rep : Frame.Represents (LoopZero.saved regs data) buf)
    (slots : FullLive.Slots .residual lane buf (LoopZero.saved regs data)) :
    let saved := LoopZero.saved regs data
    let packed := LoopPack.result (LoopZero.registers regs data) saved
    FullCombine.Output .residual lane buf packed saved := by
  let saved := LoopZero.saved regs data
  let zero := LoopZero.registers regs data
  let packed := LoopPack.result zero saved
  have sp : zero 2 = top := live.stack
  have raw : LoopOutside.RawFor ResidualMask.slice top lane buf ⟨⟨0x6006479c, zero⟩, saved⟩ := by
    refine ⟨rfl, rep, sp, ?_⟩
    simp (disch := decide +kernel) only [saved, LoopZero.saved, live.stack, XorFrame.load_other,
      RV32Word.load_store, ResidualMask.zero buf active positive]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have remaining : zero 20 = 120 - 8 * (lane - 1) := by
    change RV32Word.load saved (regs 2 + 108) = _; rw [live.stack]; exact slots.remaining
  have delta : zero 27 = FullEntry.position .residual lane - LeafFinal.src.len := by
    change RV32Word.load saved (regs 2 + 112) = _; rw [live.stack]; exact slots.delta
  have joined := LoopPackValue.pack (domain := 1) raw live.zero remaining (delta.trans (relative lane)) slots.tag
  have ptr : packed 18 = regs 18 := rfl
  have src : packed 21 = regs 21 := rfl
  have stack : packed 2 = top := sp
  refine ⟨stack, ptr.trans live.ptr, live.last, src.trans live.src, remaining, delta, ?_,
    joined.trans (ResidualMask.lane buf active)⟩
  change LoopXorValue.StateBytes packed (FullPack.word packed saved) buf lane
  unfold LoopXorValue.StateBytes FullPack.word
  rw [stack]
  exact ⟨live.state0, live.state1, live.state2, slots.state3, slots.state4, slots.state5,
    slots.state6, slots.state7⟩

theorem run {fetch : Fetch} (pack : LoopPack.Code fetch) (xorCode : LoopXor.Code fetch)
    (stores : LoopStores.Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {lane : UInt32} (active : lane < 17) (positive : 0 < lane) {buf : Buf} {regs : Frame.Regs}
    {data : RV32Memory.Bytes} (live : FullLive.Registers .residual lane buf regs)
    (rep : Frame.Represents (LoopZero.saved regs data) buf)
    (slots : FullLive.Slots .residual lane buf (LoopZero.saved regs data)) :
    let saved := LoopZero.saved regs data
    ∃ final, RV32Memory.run fetch LeafSeed.inner 168 ⟨⟨0x6006479c, LoopZero.registers regs data⟩, saved⟩ = some final ∧
      FullWrite.Ready .residual lane (FullWrite.updated .residual lane buf active) final ∧
      LoopFrame.Kept top saved final.data := by
  have sp : LoopZero.registers regs data 2 = top := live.stack
  have ran := LoopPack.run pack (allowed := LeafSeed.inner) (LoopZero.registers regs data) (LoopZero.saved regs data)
    (by rw [sp]; simp only [LoopPack.block, LoopPack.lower, LoopPack.upper, LoopPack.last, List.cons_append,
          List.nil_append, RV32Block.Permits, true_and, and_true]; decide +kernel)
  obtain ⟨final, body, ready, kept⟩ := FullWrite.advance xorCode stores runtime active rep slots
    (output active positive live rep slots)
  exact ⟨final, (RV32Memory.run_append ran 100).trans body, ready, kept⟩

end LeanKey.Machine.ResidualCombine

#print axioms LeanKey.Machine.ResidualCombine.relative
#print axioms LeanKey.Machine.ResidualCombine.output
#print axioms LeanKey.Machine.ResidualCombine.run
