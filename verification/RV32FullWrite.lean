import verification.RV32FullCombine
import verification.RV32LoopWrite

set_option autoImplicit false

namespace LeanKey.Machine.FullWrite

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast FullEntry

def updated (block : Phase) (lane : UInt32) (buf : Buf) (active : lane < 17) :=
  let bound := UInt32.lt_trans active (by decide : (17 : UInt32) < 50)
  st buf lane (ld buf lane bound ^^^ lw buf LeafFinal.src 1 block.finalBlock block.offset lane) bound

structure Ready (block : Phase) (lane : UInt32) (buf : Buf) (mid : Machine) : Prop where
  pc : mid.cpu.pc = 0x60064928
  rep : Frame.Represents mid.data buf
  stack : mid.cpu.regs 2 = top
  count : mid.cpu.regs 26 = lane - 17
  ptr : mid.cpu.regs 18 = Wipe.base + (LeafFinal.src.off + FullEntry.position block lane)
  src : mid.cpu.regs 21 = LeafFinal.src.off + FullEntry.position block lane
  remaining : mid.cpu.regs 20 = 120 - 8 * (lane - 1)
  delta : mid.cpu.regs 27 = FullEntry.position block lane - LeafFinal.src.len
  base : RV32Word.load mid.data (top + 44) = Wipe.base
  tag : RV32Word.load mid.data (top + 48) = 1
  flag : RV32Word.load mid.data (top + 52) = block.flag
  start : RV32Word.load mid.data (top + 76) = 0
  size : RV32Word.load mid.data (top + 120) = LeafFinal.src.len
  last : RV32Word.load mid.data (top + 100) = LoopWindow.lastAddr lane
  pos : RV32Word.load mid.data (top + 116) = FullEntry.position block lane

theorem advance {fetch : Fetch} (xorCode : LoopXor.Code fetch) (code : LoopStores.Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {block : Phase} {lane : UInt32} (active : lane < 17)
    {buf : Buf} {regs : Frame.Regs} {data : RV32Memory.Bytes} (rep : Frame.Represents data buf)
    (slots : FullLive.Slots block lane buf data) (out : FullCombine.Output block lane buf regs data) :
    ∃ final, RV32Memory.run fetch LeafSeed.inner 100 ⟨⟨0x6006485c, regs⟩, data⟩ = some final ∧
      Ready block lane (updated block lane buf active) final ∧ LoopFrame.Kept top data final.data := by
  have step := LoopXor.run xorCode (allowed := LeafSeed.inner) regs data (by
    rw [out.stack]; simp only [LoopXor.block, RV32Block.Permits, true_and, and_true]; decide +kernel)
  let live := LoopXor.result regs data
  obtain ⟨value, count, sp, last⟩ := LoopXorValue.computed (UInt32.lt_trans active (by decide)) out.state
  rw [out.joined] at value
  rw [FullPack.word, out.stack, slots.count] at count
  have addr : live 19 = LoopWindow.lastAddr lane := last.trans out.last
  have ran := LoopStores.run code runtime LeafSeed.inner live data (by
    intro pos
    have small : UInt32.ofNat pos.val < 8 := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat']; change pos.val % 4294967296 < 8; omega
    rw [addr]; exact (LoopWindow.read LeafSeed.region.1 rep active small).1)
  rw [addr, LoopWrite.addresses] at ran
  have same := LoopStoreValue.saved data active (live 9) (live 8) apart
  have represented := LoopStoreValue.refines rep (UInt32.lt_trans active (by decide)) (live 9) (live 8)
  change LaneXor.pair (live 9) (live 8) = _ at value
  rw [value] at represented
  refine ⟨_, (RV32Memory.run_append step 78).trans ran, ?_, fun slot _ hi => same slot hi⟩
  refine ⟨rfl, represented, sp.trans out.stack, count, out.ptr, out.src, out.remaining, out.delta,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [same, slots.base, slots.tag, slots.flag, slots.start,
      slots.len, slots.last, slots.pos]

end LeanKey.Machine.FullWrite

#print axioms LeanKey.Machine.FullWrite.advance
