import verification.RV32LaneValue
import verification.RV32LaneStep
import verification.RV32LaneSlots

set_option autoImplicit false

namespace LeanKey.Machine.LaneDispatch

open LeanNative LeanNative.RV32Leaf LeanKey.Fast LeanKey.Upstream _root_.Spec.Fast LaneSweep

def sp (regs : Frame.Regs) := XorFrame.sp (FirstLane.caller regs)

structure Stack (allowed : RV32Memory.Writable) (regs : Frame.Regs) : Prop where
  first : FirstLane.Stack allowed regs
  safe : ∀ part ∈ parts, Safe allowed (sp regs) part

theorem stack_witness (regs : Frame.Regs) (top : regs 2 = 0x611ffff0) :
    Stack Frame.sampleRam regs := by
  refine ⟨FirstLane.stack_witness regs top, ?_⟩
  have position : sp regs = 1629486784 := by
    simp [sp, XorFrame.sp, FirstLane.caller, SpongeFrame.pushed, SpongeFrame.sp, Address.caller,
      KeygenFrame.pushed, KeygenFrame.sp, FinishFrame.pushed, FinishFrame.sp, top]
  rw [position]
  simp only [parts, List.forall_mem_cons]
  decide +kernel

def state (input : Buf) := zeroF (KeygenSponge.prepared input) 0
def bytes (input : Buf) (lane pos : UInt32) := at_ input (8 * lane.toNat + pos.toNat)

def offset (lane : UInt32) := UInt32.ofNat (8 * lane.toNat)

theorem start {regs : Frame.Regs} {data : RV32Memory.Bytes} {input : Buf}
    {initial : RV32Memory.Machine} (first : FirstLane.LoadedByte regs data input initial) :
    Ready initial.cpu.regs (sp regs) 0 ∧
    RV32Word.load initial.data (sp regs + 60) = (at_ (state input) 0).toUInt32 := by
  obtain ⟨_, _, _, prior, indexed, final, mem⟩ := first
  obtain ⟨_, ptr, lane, rep, stack, before, _, index, _⟩ := indexed
  have base : prior.cpu.regs 9 = Wipe.base := by rw [index]; rfl
  constructor
  · rw [final]; exact ⟨stack, base, lane⟩
  · rw [mem, LaneLoad.saved, sp, stack, RV32Word.load_store]
    exact congrArg UInt8.toUInt32 (rep 0 (by decide))

def packed (data : RV32Memory.Bytes) (top : UInt32) : UInt64 :=
  let word := fun slot => RV32Word.load data (top + slot)
  LanePack.pack (word 60) (word 56) (word 44) (word 40) (word 36) (word 32) (word 28) (word 24)

theorem refines {fetch : Fetch} (layout : LaneSweep.Layout fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) {top : UInt32} (apart : Apart top)
    (safe : ∀ part ∈ parts, Safe allowed top part) {regs : Frame.Regs}
    {data : RV32Memory.Bytes} (input : Buf) (rep : Frame.Represents data input)
    (lane : UInt32) (active : lane < 17) (ready : Ready regs top (offset lane))
    (first : RV32Word.load data (top + 60) = (at_ input (8 * lane.toNat)).toUInt32) :
    let output := parts.foldl (LaneSweep.write top (offset lane) (bytes input lane)) data
    RV32Memory.run fetch allowed 95 ⟨⟨0x60064146, regs⟩, data⟩ = some
      ⟨⟨0x60064212, registers (bytes input lane) (masked regs) 0x6006414a parts⟩, output⟩ ∧
    Frame.Represents output input ∧ LanePack.Values output top input lane ∧
    packed output top = ld input lane (UInt32.lt_trans active (by decide)) := by
  have inside (pos : UInt32) (small : pos < 8) : 8 * lane.toNat + pos.toNat < Fast.arena := by
    change lane.toNat < 17 at active
    change pos.toNat < 8 at small
    change _ < 65536; omega
  have bounds : Bounds (offset lane) := by
    intro pos small
    have fits := inside pos small
    have hi := Frame.arena_bound _ fits
    rw [UInt32.ofNat_add, UInt32.ofNat_toNat] at hi
    refine ⟨?_, hi⟩
    change 8 * lane.toNat + pos.toNat < 65536 at fits
    unfold offset
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_ofNat']
    change 1627389952 ≤ (1627389952 + (8 * lane.toNat % 4294967296 + pos.toNat) % 4294967296) % 4294967296
    omega
  have reads : Reads data (offset lane) (bytes input lane) := by
    intro pos small
    have source := rep _ (inside pos small)
    rw [UInt32.ofNat_add, UInt32.ofNat_toNat] at source
    exact source
  obtain ⟨loaded, same⟩ := sweep layout runtime permits apart bounds safe ready reads
  have values := LanePack.values data top (offset lane) input lane first
  exact ⟨loaded, fun pos ok => (same _ (Frame.arena_bound pos ok)).trans (rep pos ok),
    values, LanePack.roundtrip _ values⟩

def LoadedLane (regs : Frame.Regs) (data : RV32Memory.Bytes) (input : Buf)
    (final : RV32Memory.Machine) : Prop :=
  final.cpu.pc = 0x60064212 ∧ Frame.Represents final.data (state input) ∧
  LanePack.Values final.data (sp regs) (state input) 0 ∧
  packed final.data (sp regs) = ld (state input) 0 (by decide) ∧
  ∃ initial, FirstLane.LoadedByte regs data input initial ∧
    final.cpu.regs = registers (bytes (state input) 0) (masked initial.cpu.regs) 0x6006414a parts ∧
    final.data = parts.foldl (LaneSweep.write (sp regs) 0 (bytes (state input) 0)) initial.data

theorem dispatch {fetch : Fetch} (code : FirstLane.Code fetch) (layout : LaneSweep.Layout fetch)
    (allowed : RV32Memory.Writable) (permits : Wipe.Permits allowed)
    (regs : Frame.Regs) (stack : Stack allowed regs) (data : RV32Memory.Bytes)
    (input : Buf) (rep : Frame.Represents data input) (ptr : regs 10 = Wipe.base) :
    ∃ steps final, RV32Memory.run fetch allowed steps ⟨⟨Frame.entry, regs⟩, data⟩ = some final ∧
      (Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        LoadedLane regs data input final ∨
       ¬ Authorized (bytesAt input 500 36) (regs 11) (regs 12) (regs 13, regs 14) (regs 15, regs 16) ∧
        RefusalReturn regs data final) := by
  obtain ⟨steps, initial, ran, result⟩ := FirstLane.dispatch code allowed permits regs stack.first
    data input rep ptr
  rcases result with ⟨authorized, first⟩ | denied
  · obtain ⟨ready, slot⟩ := start first
    obtain ⟨loaded, represented, values, word⟩ := refines layout code.block.clear.runtime permits
      stack.first.inner.2.2.2.2.2 stack.safe (state input) first.2.2.1 0 (by decide) ready slot
    rw [← first.1] at loaded
    have executed := (RV32Memory.run_append ran 95).trans loaded
    exact ⟨_, _, executed, .inl ⟨authorized, rfl, represented, values, word,
      initial, first, rfl, rfl⟩⟩
  · exact ⟨steps, initial, ran, .inr denied⟩

end LeanKey.Machine.LaneDispatch

#print axioms LeanKey.Machine.LaneDispatch.stack_witness
#print axioms LeanKey.Machine.LaneDispatch.start
#print axioms LeanKey.Machine.LaneDispatch.refines
#print axioms LeanKey.Machine.LaneDispatch.dispatch
