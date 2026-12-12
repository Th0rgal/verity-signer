import verification.RV32ThirdRead
import verification.RV32OptionalRead
import verification.RV32FourthGate
import verification.RV32FifthGate

set_option autoImplicit false

namespace LeanKey.Machine.MoreReads

open LeanNative LeanNative.RV32Leaf LeanKey.Fast

structure Code (fetch : Fetch) : Prop where
  fourth : FourthGate.Code fetch 0x60064282 ∧ FourthGate.Code fetch 0x600643a0 ∧
    fetchInst fetch 0x6006428a = some (.li 8 0)
  fifth : FifthGate.Code fetch 0x600643ce ∧ FifthGate.Code fetch 0x6006428c ∧
    fetchInst fetch 0x600643d6 = some (.li 20 0)

def fourth (regs : Frame.Regs) (data : RV32Memory.Bytes) :=
  OptionalRead.result (FourthGate.registers regs) data 0x600643a8 18 9 8

def fifth (regs : Frame.Regs) (data : RV32Memory.Bytes) :=
  OptionalRead.result (FifthGate.registers regs) (FifthGate.saved regs data) 0x60064294 23 9 20

def cost (pos len : UInt32) : Nat := if pos < len then 15 else 1

theorem refines {fetch : Fetch} (code : Code fetch) (reads : RegionRead.Layout fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) {pc : UInt32} (entry : pc = 0x60064282 ∨ pc = 0x600643a0)
    (regs : Frame.Regs) (access : RV32Memory.wordAllowed allowed (regs 2 + 8) = true)
    (apart : LaneSweep.Apart (regs 2)) {data : RV32Memory.Bytes} {input : Buf}
    (rep : Frame.Represents data input) (region : Region) (off : regs 21 = region.off)
    (len : regs 22 = region.len) :
    let mid := fourth regs data
    let last := fifth mid data
    let pos := regs 25 + regs 20
    let next := regs 25 + regs 23
    let steps := (2 + cost pos region.len) + (3 + cost next region.len)
    RV32Memory.run fetch allowed steps ⟨⟨pc, regs⟩, data⟩ = some
      ⟨⟨if next < region.len then 0x600642ba else 0x600643d8, last⟩, FifthGate.saved mid data⟩ ∧
      Frame.Represents (FifthGate.saved mid data) input ∧ mid 2 = regs 2 ∧
      last 24 = regs 24 ∧ last 19 = regs 19 ∧
      last 8 = (rdz input region pos).toUInt32 ∧ last 20 = (rdz input region next).toUInt32 := by
  have gate : FourthGate.Code fetch pc := by
    rcases entry with rfl | rfl
    · exact code.fourth.1
    · exact code.fourth.2.1
  have start := FourthGate.run gate allowed regs data
  obtain ⟨first, byte⟩ := OptionalRead.follow reads.2.2.2.1 code.fourth.2.2 runtime permits
    (FourthGate.registers regs) rep region off len start
  let mid := fourth regs data
  have top : mid 2 = regs 2 := OptionalRead.kept _ _ _ _ _ _ _ (by decide)
  have src : mid 21 = regs 21 := OptionalRead.kept _ _ _ _ _ _ _ (by decide)
  have size : mid 22 = regs 22 := OptionalRead.kept _ _ _ _ _ _ _ (by decide)
  have base : mid 25 = regs 25 := OptionalRead.kept _ _ _ _ _ _ _ (by decide)
  have part : mid 23 = regs 23 := OptionalRead.kept _ _ _ _ _ _ _ (by decide)
  have pos : FourthGate.registers regs 18 = regs 25 + regs 20 := UInt32.add_comm _ _
  have length : FourthGate.registers regs 22 = region.len := len
  rw [pos, length] at first
  rw [pos] at byte
  have other : FifthGate.Code fetch (if regs 25 + regs 20 < region.len then
      (0x600643a8 : UInt32) + 38 else 0x6006428a + 2) := by
    split
    · exact code.fifth.1
    · exact code.fifth.2.1
  have saved : Frame.Represents (FifthGate.saved mid data) input := by
    intro addr fits
    rw [FifthGate.saved, top, LaneSweep.unchanged apart (by decide) (Frame.arena_bound addr fits),
      rep addr fits]
  have branch := FifthGate.run other allowed mid data (by rw [top]; exact access)
  obtain ⟨second, value⟩ := OptionalRead.follow reads.2.2.2.2 code.fifth.2.2 runtime permits
    (FifthGate.registers mid) saved region (src.trans off) (size.trans len) branch
  have next : FifthGate.registers mid 23 = regs 25 + regs 23 := by
    change mid 23 + mid 25 = _
    rw [base, part, UInt32.add_comm]
  have limit : FifthGate.registers mid 22 = region.len := size.trans len
  rw [next, limit] at second
  rw [next] at value
  refine ⟨(RV32Memory.run_append first _).trans second, saved, top, ?_, ?_, ?_, value⟩
  · exact (OptionalRead.kept (FifthGate.registers mid) _ 0x60064294 23 9 20 24 (by decide)).trans
      (OptionalRead.kept (FourthGate.registers regs) data 0x600643a8 18 9 8 24 (by decide))
  · exact (OptionalRead.kept (FifthGate.registers mid) _ 0x60064294 23 9 20 19 (by decide)).trans
      (OptionalRead.kept (FourthGate.registers regs) data 0x600643a8 18 9 8 19 (by decide))
  · exact (OptionalRead.kept (FifthGate.registers mid) _ 0x60064294 23 9 20 8 (by decide)).trans byte

end LeanKey.Machine.MoreReads

#print axioms LeanKey.Machine.MoreReads.refines
