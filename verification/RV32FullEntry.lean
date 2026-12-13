import verification.RV32WholeStore
import verification.RV32LoopWindow

set_option autoImplicit false

namespace LeanKey.Machine.FullEntry

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def top : UInt32 := 0x611ffe80

theorem apart : LaneSweep.Apart top := by
  intro off small
  rw [UInt32.le_iff_toNat_le, UInt32.toNat_add]
  change off.toNat < 176 at small
  simp only [top, Wipe.limit, UInt32.reduceToNat]; omega

inductive Phase where
  | full (block : Fin 5)
  | residual

instance : Coe (Fin 5) Phase := ⟨Phase.full⟩

def Phase.offset : Phase → UInt32
  | .full block => WholeRead.offset block
  | .residual => 680

def Phase.finalBlock : Phase → Bool
  | .full _ => false
  | .residual => true

def Phase.flag (phase : Phase) : UInt32 := if phase.finalBlock then 1 else 0

def position (block : Phase) (lane : UInt32) := block.offset + 8 * (lane - 1)

structure Ready (block : Phase) (lane : UInt32) (buf : Buf) (mid : Machine) : Prop where
  pc : mid.cpu.pc = 0x60064942
  rep : Frame.Represents mid.data buf
  stack : mid.cpu.regs 2 = top
  ptr : mid.cpu.regs 9 = LoopWindow.lastAddr lane
  count : mid.cpu.regs 11 = lane - 17
  source : mid.cpu.regs 18 = Wipe.base + (LeafFinal.src.off + position block lane)
  remaining : mid.cpu.regs 20 = 120 - 8 * (lane - 1)
  index : mid.cpu.regs 21 = LeafFinal.src.off + position block lane
  len : mid.cpu.regs 22 = LeafFinal.src.len
  pos : mid.cpu.regs 25 = position block lane
  delta : mid.cpu.regs 27 = position block lane - LeafFinal.src.len
  base : RV32Word.load mid.data (top + 44) = Wipe.base
  tag : RV32Word.load mid.data (top + 48) = 1
  flag : RV32Word.load mid.data (top + 52) = block.flag
  start : RV32Word.load mid.data (top + 76) = 0
  size : RV32Word.load mid.data (top + 120) = LeafFinal.src.len

theorem slots {block : Fin 5} {origin mid : Machine} {buf : Buf}
    (args : WholeCall.Args origin.cpu.regs (WholeRead.offset block)) (stack : origin.cpu.regs 2 = 0x611fff30)
    (stored : WholeStore.Stored block origin buf mid) :
    RV32Word.load mid.data (top + 100) = 0 ∧ RV32Word.load mid.data (top + 120) = LeafFinal.src.len ∧
    RV32Word.load mid.data (top + 52) = 0 ∧ RV32Word.load mid.data (top + 76) = 0 ∧
    RV32Word.load mid.data (top + 48) = 1 := by
  obtain ⟨prior, computed, _, written⟩ := stored.prior
  have flow := WholeHead.flow args buf
  have sp : XorFrame.sp origin.cpu.regs = top := by rw [XorFrame.sp, stack]; rfl
  rw [written]
  simp (disch := decide +kernel) only [StoreValue.written, LoopSlots.put_word apart]
  rw [computed.mem]
  simp (disch := decide +kernel) only [InputGate.saved, flow.stack, sp, XorFrame.load_other,
    RV32Word.load_store, flow.len, flow.flag, flow.lane]
  simp only [WholeState.saved, LaneSweep.parts, List.foldl_cons, List.foldl_nil, LaneSweep.write, LaneSweep.extra]
  simp (disch := decide +kernel) only [WholeState.firstData, LaneLoad.saved, sp, XorFrame.load_other,
    FirstLane.spilled, XorSetup.saved, XorFrame.pushed, ↓reduceIte, RV32Word.load_store, args.2.2.2.2.2.2.2,
    args.2.2.2.1, Fin.reduceEq, and_self]

theorem advance {fetch : Fetch} (gate : LoopGate.Code fetch) (setup : LoopSetup.Code fetch)
    {block : Fin 5} {origin mid : Machine} {buf : Buf}
    (args : WholeCall.Args origin.cpu.regs (WholeRead.offset block)) (stack : origin.cpu.regs 2 = 0x611fff30)
    (stored : WholeStore.Stored block origin buf mid) :
    ∃ final, RV32Memory.run fetch LeafSeed.inner 14 mid = some final ∧
      Ready block 1 (WholeStore.updated block buf) final ∧
      final.data = LoopSetup.saved (LoopGate.registers mid.cpu.regs mid.data) mid.data := by
  obtain ⟨index, size, flag, start, tag⟩ := slots args stack stored
  obtain ⟨prior, computed, writes, _⟩ := stored.prior
  have sp : mid.cpu.regs 2 = top := by rw [writes]; exact computed.top
  have base : mid.cpu.regs 25 = WholeRead.offset block := by rw [writes]; exact computed.offset
  have src : mid.cpu.regs 21 = LeafFinal.src.off := by rw [writes]; exact computed.region
  have test := LoopGate.run gate LeafSeed.inner mid.cpu.regs mid.data (by rw [sp]; decide +kernel)
  rw [sp, index, ite_eq_left (by decide), ← stored.pc] at test
  let entering := LoopGate.registers mid.cpu.regs mid.data
  have next := LoopSetup.run setup LeafSeed.inner entering mid.data (by
    rw [show entering 2 = top from sp]; unfold LoopSetup.Access; decide +kernel)
  have same : Frame.Represents (LoopSetup.saved entering mid.data) (WholeStore.updated block buf) := by
    intro pos fits
    rw [LoopSetup.saved, show entering 2 = top from sp,
      LaneSweep.unchanged apart (by decide) (Frame.arena_bound pos fits)]
    exact stored.rep pos fits
  refine ⟨_, (RV32Memory.run_append test 10).trans next, ?_, rfl⟩
  constructor
  · rfl
  · exact same
  all_goals simp (disch := decide +kernel) [LoopSetup.registers, entering, LoopGate.registers, sp,
    base, src, index, size, LoopSetup.saved, XorFrame.load_other, RV32Word.load_store,
    tag, flag, start, Wipe.base, position, LoopWindow.lastAddr, Phase.flag, Phase.offset, Phase.finalBlock]

end LeanKey.Machine.FullEntry

#print axioms LeanKey.Machine.FullEntry.apart
#print axioms LeanKey.Machine.FullEntry.slots
#print axioms LeanKey.Machine.FullEntry.advance
