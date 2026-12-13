import verification.RV32ResidualHead
import verification.RV32ResidualPack

set_option autoImplicit false

namespace LeanKey.Machine.ResidualRead

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast FullEntry

structure Code (fetch : Fetch) : Prop where
  state : WholeState.Code fetch
  head : ResidualHead.Code fetch
  tail : ResidualTail.Code fetch
  pad : PadHead.Code fetch
  pack : PackBlock.Code fetch
  runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes

theorem live {buf : Buf} {regs : Frame.Regs} {data : RV32Memory.Bytes}
    (ready : ResidualHead.Ready buf regs (ResidualHead.saved data buf))
    (pos : InputOffsets.Positions data top 0) :
    ResidualTail.Live buf regs ∧ ResidualTail.Slots buf (ResidualHead.saved data buf) := by
  have raw (num : Fin 8) : ResidualTail.byte buf num.val.toUInt32 = ResidualHead.byte buf num.val.toUInt32 :=
    congrArg UInt8.toUInt32 (ResidualPack.raw buf num)
  refine ⟨⟨ready.sp, ready.src, ready.len, ready.b0.trans (raw 0).symm, ready.b3.trans (raw 3).symm,
    ready.b4.trans (raw 4).symm⟩, ready.slot116, ?_, ?_, ?_, ?_, ?_, ready.b2.trans (raw 2).symm⟩
  all_goals simp (disch := decide +kernel) only [ResidualTail.word, ResidualTail.top, ResidualHead.saved,
    XorFrame.load_other, RV32Word.load_store]
  · exact pos.1
  · exact pos.2.1
  · exact pos.2.2
  · exact (raw 1).symm

theorem index {buf : Buf} {regs last : Frame.Regs} {data : RV32Memory.Bytes}
    (ready : ResidualHead.Ready buf regs (ResidualHead.saved data buf))
    (slots : ResidualTail.Slots buf (ResidualHead.saved data buf))
    (out : ResidualTail.Output buf regs last (ResidualTail.saved regs (ResidualHead.saved data buf))) :
    ResidualPack.Index last (ResidualTail.saved regs (ResidualHead.saved data buf)) := by
  refine ⟨out.r27.trans ready.x27, ?_, out.r26.trans ready.x26, out.r18.trans ready.x18,
    out.r23.trans ready.x23, ?_, ?_, ?_⟩
  all_goals rw [ResidualTail.keepWord _ _ _ (by decide +kernel) (by decide +kernel)]
  · simp (disch := decide +kernel) only [ResidualTail.word, ResidualTail.top, ResidualHead.saved,
      XorFrame.load_other, RV32Word.load_store]
  · exact slots.seven
  · exact slots.offset
  · exact slots.len

def saved (data : RV32Memory.Bytes) (buf : Buf) :=
  RV32Word.store (RV32Word.store (ResidualHead.saved data buf) (top + 20) LeafFinal.src.off)
    (top + 4) (ResidualHead.byte buf 4)

structure Packed (buf : Buf) (regs : Frame.Regs) : Prop where
  joined : PackValue.joined regs = lw buf LeafFinal.src 1 true 680 0
  stack : regs 2 = top
  offset : regs 25 = 680
  src : regs 21 = LeafFinal.src.off

theorem read {fetch : Fetch} (code : Code fetch) {buf : Buf} {regs : Frame.Regs} {data : RV32Memory.Bytes}
    (entry : ResidualHead.Live regs) (rep : Frame.Represents data buf) (pos : InputOffsets.Positions data top 0) :
    ∃ last, RV32Memory.run fetch LeafSeed.inner 242 ⟨⟨0x60064212, regs⟩, data⟩ =
      some ⟨⟨0x60064554, last⟩, saved data buf⟩ ∧ Packed buf last ∧ Frame.Represents (saved data buf) buf := by
  obtain ⟨mid, ran, same, ready⟩ := ResidualHead.run code.head code.runtime entry rep
  obtain ⟨start, slots⟩ := live ready pos
  obtain ⟨body, out⟩ := ResidualTail.run code.tail code.runtime start slots same
  obtain ⟨finish, joined, sp, offset, src⟩ := ResidualPack.run code.pad code.pack out (index ready slots out)
  have through := (RV32Memory.run_append ran 80).trans body
  have mem : saved data buf = ResidualTail.saved mid (ResidualHead.saved data buf) := by
    rw [saved, ResidualTail.saved, ready.src, ready.b4]
  rw [mem]
  exact ⟨_, (RV32Memory.run_append through 69).trans finish, ⟨joined, sp, offset, src⟩, out.rep⟩

def memory (origin : Machine) (buf : Buf) := saved (WholeState.saved origin.cpu.regs origin.data buf) buf

theorem advance {fetch : Fetch} (code : Code fetch) {buf : Buf} {origin : Machine}
    (entry : FullBlocks.Partial buf origin) :
    ∃ regs, RV32Memory.run fetch LeafSeed.inner 377 origin = some ⟨⟨0x60064554, regs⟩, memory origin buf⟩ ∧
      Packed buf regs ∧ Frame.Represents (memory origin buf) buf ∧ LanePack.Values (memory origin buf) top buf 0 := by
  have sp : XorFrame.sp origin.cpu.regs = top := by rw [XorFrame.sp, entry.stack]; rfl
  have space : FirstLane.Space LeafSeed.inner origin.cpu.regs := by
    unfold FirstLane.Space XorFrame.Accessible
    rw [sp]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, apart⟩
  have safe : ∀ part ∈ LaneSweep.parts, LaneSweep.Safe LeafSeed.inner (XorFrame.sp origin.cpu.regs) part := by
    rw [sp]; simp only [LaneSweep.parts, List.forall_mem_cons]; decide +kernel
  obtain ⟨start, rep, values, _⟩ := WholeState.run code.state code.runtime LeafSeed.region.1 origin.cpu.regs
    origin.data buf entry.rep entry.args.2.2.2.2.2.2.1 entry.args.2.2.2.2.2.2.2 space safe
  rw [← entry.pc] at start
  rw [sp] at values
  have pos : InputOffsets.Positions (WholeState.saved origin.cpu.regs origin.data buf) top 0 := by
    rw [← sp]; exact InputOffsets.sweep _ _ _ _
  obtain ⟨regs, body, packed, same⟩ := read code (ResidualHead.flow entry) rep pos
  refine ⟨regs, (RV32Memory.run_append start 242).trans body, packed, same, ?_⟩
  simpa (disch := decide +kernel) only [memory, saved, ResidualHead.saved, LanePack.Values,
    XorFrame.load_other] using values

end LeanKey.Machine.ResidualRead

#print axioms LeanKey.Machine.ResidualRead.live
#print axioms LeanKey.Machine.ResidualRead.index
#print axioms LeanKey.Machine.ResidualRead.read
#print axioms LeanKey.Machine.ResidualRead.advance
