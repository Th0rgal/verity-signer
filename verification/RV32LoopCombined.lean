import verification.RV32LoopPackValue
import verification.RV32LoopFrame

set_option autoImplicit false

namespace LeanKey.Machine.LoopCombined

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Block LeanKey.Fast LaneDispatch

structure Code (fetch : Fetch) : Prop where
  first : LoopInFirst.Code fetch
  middle : LoopInMiddle.Code fetch
  last : LoopInLast.Code fetch
  zero : LoopZero.Code fetch
  pack : LoopPack.Code fetch
  xorBlock : LoopXor.Code fetch
  runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes

theorem read {fetch : Fetch} (code : Code fetch) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : EightBytes.Stack allowed regs)
    {lane : UInt32} {input : Buf} {mid : RV32Memory.Machine}
    (ready : LoopRead.Ready (sp regs) lane input mid) (active : lane < 17) :
    ∃ final, RV32Memory.run fetch allowed (if lane < 9 then 161 else 32) mid = some final ∧
      LoopOutside.Raw (sp regs) lane input final ∧ LoopLive.Live (sp regs) lane input final ∧
      LoopFrame.Kept (sp regs) mid.data final.data := by
  have top := (LoopRead.live ready).2.1.x2
  split
  · rename_i early
    exact ⟨_, LoopInside.run code.first code.middle code.last code.runtime permits stack ready early,
      LoopInside.raw permits ready stack.prior.prior.prior.prior.prior.first.inner.2.2.2.2.2 early,
      LoopLive.inside ready, LoopFrame.inside top⟩
  · rename_i late
    obtain ⟨ran, raw⟩ := LoopOutside.run code.zero stack ready active late
    exact ⟨_, ran, raw, LoopLive.outside ready, LoopFrame.outside top⟩

theorem access {allowed : RV32Memory.Writable} {regs : Frame.Regs}
    (stack : EightBytes.Stack allowed regs) : Permits allowed (sp regs) LoopPack.block := by
  obtain ⟨p72, p68, p64, p60, p56, _⟩ := LoopOutside.access stack
  simp only [LoopPack.block, LoopPack.lower, LoopPack.upper, LoopPack.last, List.cons_append,
    List.nil_append, Permits, true_and, and_true]
  exact ⟨stack.prior.prior.prior.prior.prior.first.inner.2.1, p56, p72, p68, p64, p60⟩

def Computed (top lane : UInt32) (input : Buf) (final : RV32Memory.Machine) : Prop :=
  ∃ active : lane < 50, final.cpu.pc = 0x60064892 ∧ Frame.Represents final.data input ∧
    LaneXor.pair (final.cpu.regs 9) (final.cpu.regs 8) =
      ld input lane active ^^^ lw input KeygenSponge.src 31 true 0 lane ∧
    ∃ mid, LoopLive.Live top lane input mid ∧ mid.cpu.regs 2 = top ∧ final.data = mid.data ∧
      final.cpu.regs = LoopXor.result (LoopPack.result mid.cpu.regs mid.data) mid.data

theorem advance {fetch : Fetch} (code : Code fetch) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : EightBytes.Stack allowed regs)
    {lane : UInt32} {input : Buf} {mid : RV32Memory.Machine}
    (ready : LoopRead.Ready (sp regs) lane input mid) (active : lane < 17) :
    ∃ final, RV32Memory.run fetch allowed ((if lane < 9 then 161 else 32) + 90) mid = some final ∧
      Computed (sp regs) lane input final ∧ LoopFrame.Kept (sp regs) mid.data final.data := by
  obtain ⟨loaded, ran, raw, live, kept⟩ := read code permits stack ready active
  have top := raw.2.2.1
  have packed := LoopPack.run code.pack loaded.cpu.regs loaded.data (by rw [top]; exact access stack)
  rw [← raw.1] at packed
  let regs1 := LoopPack.result loaded.cpu.regs loaded.data
  have sp1 : regs1 2 = sp regs := top
  have xorStep := LoopXor.run code.xorBlock regs1 loaded.data (by rw [sp1]; exact LoopXorValue.access stack)
  have both := (RV32Memory.run_append packed 22).trans xorStep
  have full := (RV32Memory.run_append ran 90).trans both
  have bound := UInt32.lt_trans active (by decide : (17 : UInt32) < 50)
  refine ⟨_, full, ⟨bound, rfl, raw.2.1, ?_, loaded, live, top, rfl, rfl⟩, kept⟩
  have state : LoopXorValue.StateBytes regs1 (fun off => RV32Word.load loaded.data (regs1 2 + off))
      input lane := by rw [sp1]; exact live.state
  have value := (LoopXorValue.computed bound state).1
  rw [← LoopPackValue.pack raw live.x8 live.x20 live.x27 live.slot48]
  exact value

end LeanKey.Machine.LoopCombined

#print axioms LeanKey.Machine.LoopCombined.read
#print axioms LeanKey.Machine.LoopCombined.access
#print axioms LeanKey.Machine.LoopCombined.advance
