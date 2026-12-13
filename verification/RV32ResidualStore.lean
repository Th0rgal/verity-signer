import verification.RV32ResidualRead

set_option autoImplicit false

namespace LeanKey.Machine.ResidualStore

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

structure Code (fetch : Fetch) : Prop where
  read : ResidualRead.Code fetch
  xorCode : LaneXor.Code fetch
  write : WriteLane.Code fetch
  shifts : WriteShifts.Code fetch

def value (buf : Buf) := ld buf 0 (by decide) ^^^ lw buf LeafFinal.src 1 true 680 0

def updated (buf : Buf) := st buf 0 (value buf) (by decide)

structure Stored (origin : Machine) (buf : Buf) (final : Machine) : Prop where
  pc : final.cpu.pc = 0x60064760
  rep : Frame.Represents final.data (updated buf)
  stack : final.cpu.regs 2 = FullEntry.top
  offset : final.cpu.regs 25 = 680
  src : final.cpu.regs 21 = LeafFinal.src.off
  written : ∃ low high, LaneXor.pair low high = value buf ∧
    final.data = StoreValue.written (ResidualRead.memory origin buf) low high

private theorem pointers {origin buf} (entry : FullBlocks.Partial buf origin) :
    LanePointers.Saved (ResidualRead.memory origin buf) FullEntry.top := by
  have sp : XorFrame.sp origin.cpu.regs = FullEntry.top := by rw [XorFrame.sp, entry.stack]; rfl
  let live := WholeState.registers origin.cpu.regs buf
  have stack : live 2 = FullEntry.top := (ResidualHead.flow entry).sp
  have prior := WholeStore.pointers origin.cpu.regs origin.data buf live (stack.trans sp.symm)
  rw [sp] at prior
  simpa (disch := decide +kernel) only [LanePointers.Saved, InputGate.saved, stack,
    ResidualRead.memory, ResidualRead.saved, ResidualHead.saved, XorFrame.load_other] using prior

theorem advance {fetch : Fetch} (code : Code fetch) {origin : Machine} {buf : Buf}
    (entry : FullBlocks.Partial buf origin) :
    ∃ final, RV32Memory.run fetch LeafSeed.inner 488 origin = some final ∧ Stored origin buf final := by
  obtain ⟨regs, read, packed, rep, slots⟩ := ResidualRead.advance code.read entry
  let data := ResidualRead.memory origin buf
  let out := LaneXor.result regs data
  have xorRun := LaneXor.run code.xorCode (allowed := LeafSeed.inner) regs data (by
    rw [packed.stack]; simp only [LaneXor.block, RV32Block.Permits, true_and, and_true]; decide +kernel)
  have vals : LanePack.Values data (regs 2) buf 0 := packed.stack.symm ▸ slots
  have state := LanePack.roundtrip (by decide) vals
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := vals
  have joined : LaneXor.pair (out 8) (out 22) = value buf := by
    rw [value, ← packed.joined, ← state]
    exact XorValue.computed regs (fun off => RV32Word.load data (regs 2 + off))
      _ _ _ _ _ _ _ _ v0 v1 v2 v3 v4 v5 v6 v7
  have write := WriteLane.run code.write code.shifts code.read.runtime LeafSeed.region.1 FullEntry.apart
    (by unfold WriteStep.Access; decide +kernel) (pointers entry) out packed.stack
  have same := StoreValue.refines rep (out 8) (out 22)
  rw [joined] at same
  exact ⟨_, (RV32Memory.run_append ((RV32Memory.run_append read 25).trans xorRun) 86).trans write,
    rfl, same, packed.stack, packed.offset, packed.src, _, _, joined, rfl⟩

end LeanKey.Machine.ResidualStore

#print axioms LeanKey.Machine.ResidualStore.advance
