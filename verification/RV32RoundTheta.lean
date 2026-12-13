import verification.RV32ThetaWrite

set_option autoImplicit false

namespace LeanKey.Machine.RoundTheta

open LeanNative LeanNative.RV32Leaf RoundsStack

structure Code (fetch : Fetch) : Prop where
  runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes
  gate : RoundsGate.Code fetch
  read : RoundsRead.Code fetch
  pack : RoundsPack.Code fetch
  column : RoundsColumn.Code fetch
  bytes : RoundsBytes.Code fetch
  tail : RoundsTailRead.Code fetch
  box : CopyBlock.Call fetch 0x60062c62
  block : ThetaBlock.Code fetch
  finish : ThetaFinish.Code fetch
  mix : ThetaXor.Code fetch
  stores : ThetaStores.Code fetch

theorem advance {fetch : Fetch} (code : Code fetch) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : Stack allowed regs)
    {input : RoundState.Input} {mid : RV32Memory.Machine} (entry : RoundBegin.Entry (sp regs) input mid) :
    ∃ final, RV32Memory.run fetch allowed 1121 mid = some final ∧ ThetaWrite.Ready regs input final := by
  obtain ⟨_, gate, ready⟩ := RoundBegin.gate code.gate code.runtime permits stack entry
  obtain ⟨_, spill, lane⟩ := RoundsLane.advance code.read code.pack code.runtime permits stack ready
  obtain ⟨_, sweep, column⟩ := RoundsColumn.advance code.column code.runtime permits stack lane
  obtain ⟨_, saves, bytes⟩ := RoundsBytes.advance code.bytes code.runtime permits stack column
  obtain ⟨_, tail, theta⟩ := ThetaEntry.advance code.tail code.box code.runtime permits stack bytes
  obtain ⟨_, rotate, parity⟩ := ThetaParity.advance code.block code.finish permits stack theta
  obtain ⟨final, write, result⟩ := ThetaWrite.advance code.mix code.stores code.runtime permits stack parity
  have packed := (RV32Memory.run_append gate 77).trans spill
  have swept := (RV32Memory.run_append packed 430).trans sweep
  have saved := (RV32Memory.run_append swept 270).trans saves
  have readTail := (RV32Memory.run_append saved 125).trans tail
  have mixed := (RV32Memory.run_append readTail 103).trans rotate
  exact ⟨final, (RV32Memory.run_append mixed 103).trans write, result⟩

end LeanKey.Machine.RoundTheta

#print axioms LeanKey.Machine.RoundTheta.advance
