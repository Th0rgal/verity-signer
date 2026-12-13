import verification.RV32FullBlocks
import verification.RV32ResidualTail

set_option autoImplicit false

namespace LeanKey.Machine.ResidualPack

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Block LeanKey.Fast PackBlock

theorem pack (word : UInt32 → UInt32) (regs : Frame.Regs) (byte : UInt32 → UInt8)
    (len : regs 15 = 688) (off1 : word 16 = 681) (off2 : regs 26 = 682) (off3 : regs 18 = 683)
    (off4 : regs 23 = 684) (off5 : regs 19 = 685) (off6 : regs 24 = 686) (off7 : regs 20 = 687)
    (end7 : word 112 = 7) (b0 : regs 11 = (byte 0).toUInt32) (b1 : word 8 = (byte 1).toUInt32)
    (b2 : word 12 = (byte 2).toUInt32) (b3 : regs 8 = (byte 3).toUInt32)
    (b4 : word 4 = (byte 4).toUInt32) (b5 : regs 9 = (byte 5).toUInt32)
    (b6 : regs 16 = (byte 6).toUInt32) (b7 : regs 10 = (byte 7).toUInt32) :
    PackValue.joined (block.foldl (update word) regs) = LanePack.pack (byte 0).toUInt32 (byte 1).toUInt32
      (byte 2).toUInt32 (byte 3).toUInt32 (byte 4).toUInt32 (byte 5).toUInt32
      (byte 6).toUInt32 (byte 7).toUInt32 := by
  rw [← PackWords.join]
  simp [PackValue.joined, block, lower, upper, last, update, value, Op.eval, len, off1, off2, off3,
    off4, off5, off6, off7, end7, b0, b1, b2, b3, b4, b5, b6, b7, PadValue.low]

theorem raw (buf : Buf) : ∀ idx : Fin 8,
    inB buf LeafFinal.src 1 true 680 idx.val.toUInt32 = rdz buf LeafFinal.src (680 + idx.val.toUInt32) := by
  intro idx
  have bounds := (by decide : ∀ num : Fin 8, 680 + num.val.toUInt32 ≠ LeafFinal.src.len ∧
    num.val.toUInt32 ≠ 135) idx
  simp [inB, bounds.1, bounds.2]

structure Index (regs : Frame.Regs) (data : RV32Memory.Bytes) : Prop where
  first : regs 27 = 680
  second : ResidualTail.word data 16 = 681
  third : regs 26 = 682
  fourth : regs 18 = 683
  fifth : regs 23 = 684
  finalPos : ResidualTail.word data 112 = 7
  offset : ResidualTail.word data 116 = 680
  size : ResidualTail.word data 120 = 688

def result (regs : Frame.Regs) (data : RV32Memory.Bytes) :=
  PackBlock.result (PadHead.registers regs data) data

theorem run {fetch : Fetch} (pad : PadHead.Code fetch) (code : PackBlock.Code fetch)
    {buf : Buf} {prior regs : Frame.Regs} {data : RV32Memory.Bytes}
    (output : ResidualTail.Output buf prior regs data) (idx : Index regs data) :
    RV32Memory.run fetch LeafSeed.inner 69 ⟨⟨0x60064494, regs⟩, data⟩ =
      some ⟨⟨0x60064554, result regs data⟩, data⟩ ∧
    PackValue.joined (result regs data) = lw buf LeafFinal.src 1 true 680 0 ∧
    result regs data 2 = FullEntry.top ∧ result regs data 25 = 680 ∧ result regs data 21 = LeafFinal.src.off := by
  let live := PadHead.registers regs data
  have sp : live 2 = FullEntry.top := output.sp
  have head := PadHead.run pad LeafSeed.inner regs data (by rw [output.sp]; decide +kernel)
    (by rw [output.sp]; decide +kernel)
  have body := PackBlock.run code (allowed := LeafSeed.inner) live data (by
    rw [sp]; simp only [block, lower, upper, last, List.cons_append, List.nil_append, Permits,
      true_and, and_true]; decide +kernel)
  have size : live 15 = 688 := by
    change RV32Word.load data (regs 2 + 120) = _; rw [output.sp]; exact idx.size
  have first : live 11 = ResidualTail.byte buf 0 := by
    change (regs 21 ^^^ Padding.domain (regs 27) (RV32Word.load data (regs 2 + 120))
      (RV32Word.load data (regs 2 + 48))) &&& 255 = _
    have len : RV32Word.load data (regs 2 + 120) = 688 := size
    rw [idx.first, len, output.b0]
    simp [Padding.domain, Op.eval, ResidualTail.byte, PadValue.low]
  have restored := LoopRegs.restored live data
  rw [sp] at restored
  refine ⟨(RV32Memory.run_append head 61).trans body, ?_, ?_, restored.1.trans idx.offset,
    restored.2.trans output.source⟩
  · change PackValue.joined (PackBlock.result live data) = _
    unfold PackBlock.result
    rw [sp, ← Padding.pack]
    exact pack (fun off => RV32Word.load data (FullEntry.top + off)) live (inB buf LeafFinal.src 1 true 680)
      size idx.second idx.third idx.fourth idx.fifth output.idx5 output.idx6 output.idx7 idx.finalPos
      first output.b1 output.b2 output.b3 output.b4 output.b5 output.b6 output.b7
  · change PackBlock.result live data 2 = _
    simpa [PackBlock.result, block, lower, upper, last, update] using sp

end LeanKey.Machine.ResidualPack

#print axioms LeanKey.Machine.ResidualPack.pack
#print axioms LeanKey.Machine.ResidualPack.raw
#print axioms LeanKey.Machine.ResidualPack.run
