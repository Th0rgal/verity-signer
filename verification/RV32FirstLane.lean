import verification.RV32FirstBlock
import verification.RV32XorFrame
import verification.RV32XorSetup
import verification.RV32XorIndex
import verification.RV32LaneLoad

set_option autoImplicit false

namespace LeanKey.Machine.FirstLane

open LeanNative LeanNative.RV32Leaf LeanKey.Fast LeanKey.Upstream _root_.Spec.Fast

structure Code (fetch : Fetch) : Prop where
  block : FirstBlock.Code fetch
  frame : Loaded fetch XorFrame.entry XorFrame.header
  setup : Loaded fetch XorSetup.entry XorSetup.image
  index : Loaded fetch XorIndex.entry XorIndex.image
  loads : LaneLoad.Layout fetch

def caller (regs : Frame.Regs) := SpongeFrame.pushed (Address.caller regs)

def Space (allowed : RV32Memory.Writable) (regs : Frame.Regs) : Prop :=
  XorFrame.Accessible allowed regs ∧
  RV32Memory.wordAllowed allowed (XorFrame.sp regs + 48) = true ∧
  RV32Memory.wordAllowed allowed (XorFrame.sp regs + 100) = true ∧
  RV32Memory.wordAllowed allowed (XorFrame.sp regs + 96) = true ∧
  RV32Memory.wordAllowed allowed (XorFrame.sp regs + 60) = true ∧
  ∀ offset : UInt32, offset < 176 → Wipe.limit ≤ XorFrame.sp regs + offset

structure Stack (allowed : RV32Memory.Writable) (regs : Frame.Regs) : Prop where
  outer : FirstBlock.Stack allowed regs
  inner : Space allowed (caller regs)

theorem stack_witness (regs : Frame.Regs) (top : regs 2 = 0x611ffff0) :
    Stack Frame.sampleRam regs := by
  refine ⟨FirstBlock.stack_witness regs top, ?_⟩
  have position : XorFrame.sp (caller regs) = 1629486784 := by
    simp [XorFrame.sp, caller, SpongeFrame.pushed, SpongeFrame.sp, Address.caller,
      KeygenFrame.pushed, KeygenFrame.sp, FinishFrame.pushed, FinishFrame.sp, top]
  unfold Space XorFrame.Accessible
  rw [position]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_⟩
  intro offset hi
  rw [UInt32.le_iff_toNat_le, UInt32.toNat_add]
  rw [UInt32.lt_iff_toNat_lt] at hi
  change offset.toNat < 176 at hi
  change 1627455488 ≤ (1629486784 + offset.toNat) % 4294967296
  rw [Nat.mod_eq_of_lt (by omega)]; omega

def spilled (regs : Frame.Regs) (data : RV32Memory.Bytes) :=
  XorSetup.saved (XorFrame.pushed regs) (XorFrame.saved regs data)

theorem preserved {allowed : RV32Memory.Writable} {regs : Frame.Regs} (space : Space allowed regs)
    (data : RV32Memory.Bytes) (input : Buf) (rep : Frame.Represents data input) :
    Frame.Represents (spilled regs data) input := by
  intro pos inside
  have below := Frame.arena_bound pos inside
  have apart := space.2.2.2.2.2
  have different (offset : UInt32) (hi : offset < 176) :
      Wipe.base + UInt32.ofNat pos ≠ XorFrame.sp regs + offset := by
    intro same
    rw [same] at below
    exact UInt32.not_lt.mpr (apart offset hi) below
  unfold spilled XorSetup.saved
  simp only [XorFrame.pushed, ↓reduceIte]
  rw [RV32Word.store_other, RV32Word.store_other,
    XorFrame.saved_below regs data (fun off _ hi => apart off hi) _ below, rep pos inside]
  all_goals
    try simp only [UInt32.add_assoc, UInt32.reduceAdd]
    exact different _ (by decide)

def Indexed (regs : Frame.Regs) (data : RV32Memory.Bytes) (input : Buf)
    (final : RV32Memory.Machine) : Prop :=
  final.cpu.pc = 0x6006413e ∧ final.cpu.regs 10 = Wipe.base ∧ final.cpu.regs 27 = 0 ∧
  Frame.Represents final.data (zeroF (KeygenSponge.prepared input) 0) ∧
  final.cpu.regs 2 = XorFrame.sp (caller regs) ∧
  ∃ prior, FirstBlock.AtXor regs data input prior ∧
    final.cpu.regs = XorIndex.indexed (XorSetup.ready (XorFrame.pushed prior.cpu.regs)) ∧
    final.data = spilled prior.cpu.regs prior.data

theorem indexed_dispatch {fetch : Fetch} (code : Code fetch) (allowed : RV32Memory.Writable)
    (permits : Wipe.Permits allowed) (regs : Frame.Regs) (stack : Stack allowed regs)
    (data : RV32Memory.Bytes) (input : Buf) (rep : Frame.Represents data input)
    (ptr : regs 10 = Wipe.base) :
    ∃ steps final, RV32Memory.run fetch allowed steps ⟨⟨Frame.entry, regs⟩, data⟩ = some final ∧
      (Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        Indexed regs data input final ∨
       ¬ Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        RefusalReturn regs data final) := by
  obtain ⟨steps, prior, ran, result⟩ := FirstBlock.dispatch code.block allowed permits regs stack.outer
    data input rep ptr
  rcases result with ⟨authorized, atXor⟩ | denied
  · have original := atXor
    obtain ⟨pc, args, arena, middle, before, _, entered, _, kept, live, _⟩ := atXor
    have same : XorFrame.sp prior.cpu.regs = XorFrame.sp (caller regs) := by
      unfold XorFrame.sp
      rw [live.1, SpongeFrame.sp, kept 2 (by decide), entered.2.2.1]; rfl
    have space : Space allowed prior.cpu.regs := by
      unfold Space XorFrame.Accessible; rw [same]; exact stack.inner
    obtain ⟨_, _, _, _, _, _, base, lane⟩ := args
    have active : prior.cpu.regs 16 ≤ 16 := by rw [lane]; decide
    have push := XorFrame.enter code.frame prior.cpu.regs prior.data allowed space.1
    have start : prior = ⟨⟨XorFrame.entry, prior.cpu.regs⟩, prior.data⟩ := by rw [← show prior.cpu.pc = XorFrame.entry from pc]
    have pushed := (RV32Memory.run_append ran 14).trans (start.symm ▸ push :
      RV32Memory.run fetch allowed 14 prior = _)
    have setup := XorSetup.run code.setup code.block.clear.runtime (XorFrame.pushed prior.cpu.regs)
      (XorFrame.saved prior.cpu.regs prior.data) allowed active base space.2.1 space.2.2.1
    have ready := (RV32Memory.run_append pushed 21).trans setup
    have indexed := (RV32Memory.run_append ready 2).trans
      (RV32Memory.lift_run (XorIndex.run code.index _) allowed _)
    refine ⟨_, _, indexed, .inl ⟨authorized, rfl, ?_, ?_, preserved space _ _ arena,
      same, prior, original, rfl, rfl⟩⟩
    all_goals simp [XorIndex.indexed, XorSetup.ready, XorFrame.pushed, lane]
  · exact ⟨steps, prior, ran, .inr denied⟩

def LoadedByte (regs : Frame.Regs) (data : RV32Memory.Bytes) (input : Buf)
    (final : RV32Memory.Machine) : Prop :=
  final.cpu.pc = 0x60064146 ∧ final.cpu.regs 10 = 0 ∧
  Frame.Represents final.data (zeroF (KeygenSponge.prepared input) 0) ∧
  ∃ prior, Indexed regs data input prior ∧ final.cpu.regs = LaneLoad.result prior.cpu.regs 0 ∧
    final.data = LaneLoad.saved prior.data (prior.cpu.regs 2) 96 60 Wipe.base

theorem dispatch {fetch : Fetch} (code : Code fetch) (allowed : RV32Memory.Writable)
    (permits : Wipe.Permits allowed) (regs : Frame.Regs) (stack : Stack allowed regs)
    (data : RV32Memory.Bytes) (input : Buf) (rep : Frame.Represents data input)
    (ptr : regs 10 = Wipe.base) :
    ∃ steps final, RV32Memory.run fetch allowed steps ⟨⟨Frame.entry, regs⟩, data⟩ = some final ∧
      (Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        LoadedByte regs data input final ∨
       ¬ Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        RefusalReturn regs data final) := by
  obtain ⟨steps, prior, ran, result⟩ := indexed_dispatch code allowed permits regs stack data input rep ptr
  rcases result with ⟨authorized, indexed⟩ | denied
  · have pc := indexed.1
    have addr := indexed.2.1
    have arena := indexed.2.2.2.1
    have sp := indexed.2.2.2.2.1
    obtain ⟨slot96, slot60, apart⟩ := stack.inner.2.2.2
    rw [← sp] at slot96 slot60 apart
    have different (pos off : UInt32) (below : pos < Wipe.limit) (hi : off < 176) :
        pos ≠ prior.cpu.regs 2 + off := fun eq => UInt32.not_lt.mpr (apart off hi) (eq ▸ below)
    have zero := arena 0 (by decide)
    rw [ZeroLanes.bytes] at zero
    change prior.data Wipe.base = 0 at zero
    have load := LaneLoad.run code.loads.1 prior.cpu.regs prior.data allowed (by decide)
      (by rw [addr]; exact permits _ (by decide) (by decide)) slot96 slot60 (by
        intro off small
        rw [addr, UInt32.add_assoc]
        apply different _ _ (by decide)
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add]
        change off.toNat < 4 at small
        change (96 + off.toNat) % 4294967296 < 176
        omega)
    rw [addr, zero, ← pc] at load
    have executed := (RV32Memory.run_append ran 3).trans load
    refine ⟨_, _, executed, .inl ⟨authorized, by simp [pc], rfl, ?_, prior, indexed, rfl, rfl⟩⟩
    intro pos inside
    change LaneLoad.saved _ _ _ _ _ _ = _
    unfold LaneLoad.saved
    rw [RV32Word.store_other, RV32Word.store_other, arena pos inside]
    all_goals
      try simp only [UInt32.add_assoc, UInt32.reduceAdd]
      exact different _ _ (Frame.arena_bound pos inside) (by decide)
  · exact ⟨steps, prior, ran, .inr denied⟩

end LeanKey.Machine.FirstLane

#print axioms LeanKey.Machine.FirstLane.stack_witness
#print axioms LeanKey.Machine.FirstLane.preserved
#print axioms LeanKey.Machine.FirstLane.indexed_dispatch
#print axioms LeanKey.Machine.FirstLane.dispatch
