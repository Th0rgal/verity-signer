import verification.RV32WholeHead
import verification.RV32InputOffsets

set_option autoImplicit false

namespace LeanKey.Machine.WholeSlots

open LeanNative LeanNative.RV32Memory LeanKey.Fast

structure Saved (block : Fin 5) (data : RV32Memory.Bytes) (top : UInt32) : Prop where
  pos : InputOffsets.Positions data top 0
  lane : RV32Word.load data (top + 76) = 0
  offset : RV32Word.load data (top + 116) = WholeRead.offset block
  len : RV32Word.load data (top + 120) = LeafFinal.src.len
  flag : RV32Word.load data (top + 52) = 0

theorem saved {block : Fin 5} {origin final : Machine} {buf : Buf}
    (args : WholeCall.Args origin.cpu.regs (WholeRead.offset block))
    (read : WholeHead.Read block origin buf final) :
    Saved block final.data (XorFrame.sp origin.cpu.regs) := by
  let live := WholeState.registers origin.cpu.regs buf
  let data := WholeState.saved origin.cpu.regs origin.data buf
  have ready : WholeHead.Live block (XorFrame.sp origin.cpu.regs) live := WholeHead.flow args buf
  have prior : InputOffsets.Positions data (XorFrame.sp origin.cpu.regs) 0 := InputOffsets.sweep _ _ _ _
  obtain ⟨lane, offset, len, flag⟩ := InputSlots.slots live data
  rw [read.mem, ← ready.stack]
  refine ⟨?_, lane.trans ready.lane, offset.trans ready.offset, len.trans ready.len, flag.trans ready.flag⟩
  change InputOffsets.Positions (InputGate.saved live data) (live 2) 0
  simpa (disch := decide +kernel) only [InputOffsets.Positions, InputGate.saved, ready.stack,
    XorFrame.load_other] using prior

end LeanKey.Machine.WholeSlots

#print axioms LeanKey.Machine.WholeSlots.saved
