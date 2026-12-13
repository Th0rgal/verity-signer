import verification.RV32LoopPackValue
import verification.RV32ParentBoundary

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

def readSteps (profile : ShortAbsorb.Profile) (lane : UInt32) : Nat :=
  if lane < LoopRegion.full profile then 161 else if 8 * lane < profile.src.len then
    match profile with
    | .parent => 94
    | _ => 63
  else 32

theorem read {profile : ShortAbsorb.Profile} {fetch : Fetch} (code : Code fetch) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : EightBytes.Stack allowed regs)
    {lane : UInt32} {input : Buf} {mid : RV32Memory.Machine}
    (ready : LoopRead.Ready profile (sp regs) lane input mid) (active : lane < 17) :
    ∃ final, RV32Memory.run fetch allowed (readSteps profile lane) mid = some final ∧
      LoopOutside.RawFor profile.src (sp regs) lane input final ∧ LoopLive.Live profile (sp regs) lane input final ∧
      LoopFrame.Kept (sp regs) mid.data final.data := by
  have top := (LoopRead.live ready).2.1.x2
  unfold readSteps
  split
  · rename_i early
    exact ⟨_, LoopInside.run code.first code.middle code.last code.runtime permits stack ready early,
      LoopInside.raw permits ready stack.prior.prior.prior.prior.prior.first.inner.2.2.2.2.2 early,
      LoopLive.inside ready, LoopFrame.inside top⟩
  · rename_i late
    split
    · rename_i partialLane
      have index : lane.toNat < 17 := active
      have mul : (8 * lane).toNat = 8 * lane.toNat := by
        rw [UInt32.toNat_mul]; change (8 * lane.toNat) % 4294967296 = _; exact Nat.mod_eq_of_lt (by omega)
      cases profile with
      | shake =>
        change ¬ lane.toNat < 9 at late
        change (8 * lane).toNat < 72 at partialLane
        exfalso
        omega
      | chain =>
        change ¬ lane.toNat < 7 at late
        change (8 * lane).toNat < 58 at partialLane
        have eq : lane = 7 := UInt32.toNat_inj.mp (by change lane.toNat = 7; omega)
        subst lane
        obtain ⟨pc, live, size⟩ := LoopRead.live ready
        have rep : Frame.Represents mid.data input := by obtain ⟨_, _, _, h⟩ := ready; exact h
        have boundary := ChainBoundary.read code.first code.zero code.runtime permits mid.cpu.regs mid.data
          input rep (top ▸ LoopOutside.access stack)
          (top ▸ stack.prior.prior.prior.prior.prior.first.inner.2.2.2.2.2)
          live.x8 live.x10 live.x18 live.x21 live.x22 live.x23 (top ▸ size)
        rw [← pc, top] at boundary
        exact ⟨_, boundary.1, boundary.2.1, ChainBoundary.live ready, boundary.2.2⟩
      | parent =>
        change ¬ lane.toNat < 9 at late
        change (8 * lane).toNat < 76 at partialLane
        have eq : lane = 9 := UInt32.toNat_inj.mp (by change lane.toNat = 9; omega)
        subst lane
        obtain ⟨pc, live, size⟩ := LoopRead.live ready
        have rep : Frame.Represents mid.data input := by obtain ⟨_, _, _, h⟩ := ready; exact h
        have boundary := ParentBoundary.read code.first code.middle code.zero code.runtime permits mid.cpu.regs
          mid.data input rep (top ▸ LoopOutside.access stack)
          (top ▸ stack.prior.prior.prior.prior.prior.first.inner.2.2.2.2.2)
          live.x8 live.x10 live.x18 live.x21 live.x22 live.x23 (top ▸ size)
        rw [← pc, top] at boundary
        exact ⟨_, boundary.1, boundary.2.1, ParentBoundary.live ready, boundary.2.2⟩
    · rename_i noBytes
      obtain ⟨ran, raw⟩ := LoopOutside.run code.zero stack ready active (UInt32.not_lt.mp noBytes)
      exact ⟨_, ran, raw, LoopLive.outside ready, LoopFrame.outside top⟩

theorem access {allowed : RV32Memory.Writable} {regs : Frame.Regs}
    (stack : EightBytes.Stack allowed regs) : Permits allowed (sp regs) LoopPack.block := by
  obtain ⟨p72, p68, p64, p60, p56, _⟩ := LoopOutside.access stack
  simp only [LoopPack.block, LoopPack.lower, LoopPack.upper, LoopPack.last, List.cons_append,
    List.nil_append, Permits, true_and, and_true]
  exact ⟨stack.prior.prior.prior.prior.prior.first.inner.2.1, p56, p72, p68, p64, p60⟩

def Computed (profile : ShortAbsorb.Profile) (top lane : UInt32) (input : Buf) (final : RV32Memory.Machine) : Prop :=
  ∃ active : lane < 50, final.cpu.pc = 0x60064892 ∧ Frame.Represents final.data input ∧
    LaneXor.pair (final.cpu.regs 9) (final.cpu.regs 8) =
      ld input lane active ^^^ lw input profile.src profile.tag true 0 lane ∧
    ∃ mid, LoopLive.Live profile top lane input mid ∧ mid.cpu.regs 2 = top ∧ final.data = mid.data ∧
      final.cpu.regs = LoopXor.result (LoopPack.result mid.cpu.regs mid.data) mid.data

theorem advance {profile : ShortAbsorb.Profile} {fetch : Fetch} (code : Code fetch) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : EightBytes.Stack allowed regs)
    {lane : UInt32} {input : Buf} {mid : RV32Memory.Machine}
    (ready : LoopRead.Ready profile (sp regs) lane input mid) (active : lane < 17) :
    ∃ final, RV32Memory.run fetch allowed ((readSteps profile lane) + 90) mid = some final ∧
      Computed profile (sp regs) lane input final ∧ LoopFrame.Kept (sp regs) mid.data final.data := by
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
  rw [← LoopPackValue.pack (domain := profile.tag) raw live.x8 live.x20 live.x27 live.slot48]
  exact value

end LeanKey.Machine.LoopCombined

#print axioms LeanKey.Machine.LoopCombined.read
#print axioms LeanKey.Machine.LoopCombined.access
#print axioms LeanKey.Machine.LoopCombined.advance
