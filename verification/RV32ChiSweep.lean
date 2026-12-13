import verification.RV32ChiPrepare
import verification.RV32ChiSave
import verification.RV32ChiSpills

set_option autoImplicit false

namespace LeanKey.Machine.ChiSweep

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast RhoPointers ChiEntry RoundsStack

structure Code (fetch : Fetch) : Prop where
  runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes
  header : ChiIndex.Code fetch
  low : ChiLow.Code fetch
  high : ChiHigh.Code fetch
  stores : ChiCurrent.Code fetch
  left : ChiLeft.Code fetch
  right : ChiRight.Code fetch
  tail : ChiTail.Code fetch

def updateLane (buf : Buf) (index : Lane) := ChiSave.written index buf (ChiEntry.value buf index)

theorem step {fetch : Fetch} (code : Code fetch) {allowed : Writable}
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : Stack allowed regs)
    {index : Lane} {buf : Buf} {mid : Machine} (entry : Entry (sp regs) index buf mid) :
    ∃ final, RV32Memory.run fetch allowed 381 mid = some final ∧ Kept (sp regs) mid.data final.data ∧
      if more : index.val + 1 < 24 then
        Entry (sp regs) ⟨index.val + 1, more⟩ (updateLane buf index) final
      else ChiSave.Exit (sp regs) (updateLane buf index) final := by
  obtain ⟨loaded, start, kept, ready⟩ := ChiPrepare.advance code.header code.low code.high
    code.stores code.runtime permits stack entry
  obtain ⟨mixed, mix, output, keptMix⟩ := ChiMix.run code.left code.stores code.right code.runtime
    permits stack ready
  obtain ⟨pc, top, addr, next, count, base, pair, first, second, slots, rep⟩ := output
  have save : ChiSave.Ready (sp regs) index buf (ChiEntry.value buf index) mixed :=
    ⟨pc, top, base, addr, next, count, first, second, slots, rep, pair⟩
  obtain ⟨final, last, words, done⟩ := ChiSave.advance code.tail code.runtime permits stack save
  have prefixRun := (RV32Memory.run_append start 190).trans mix
  refine ⟨final, (RV32Memory.run_append prefixRun 87).trans last, (kept.trans keptMix).trans ?_, done⟩
  intro offset bound
  exact words offset (by change offset.toNat ≤ 428; omega)

theorem refines {fetch : Fetch} (code : Code fetch) {allowed : Writable}
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : Stack allowed regs)
    {index : Lane} {buf : Buf} {mid : Machine} (entry : Entry (sp regs) index buf mid) :
    ∃ final, RV32Memory.run fetch allowed (381 * (24 - index.val)) mid = some final ∧
      Kept (sp regs) mid.data final.data ∧ ChiSave.Exit (sp regs) (chiF buf (lane index)) final := by
  obtain ⟨next, ran, kept, done⟩ := step code permits stack entry
  rw [chiF, dite_eq_left (PiView.bound index)]
  change ∃ final, RV32Memory.run fetch allowed (381 * (24 - index.val)) mid = some final ∧
    Kept (sp regs) mid.data final.data ∧
    ChiSave.Exit (sp regs) (chiF (updateLane buf index) (lane index + 1)) final
  split at done
  · rename_i more
    let succ : Lane := ⟨index.val + 1, more⟩
    have inc : lane succ = lane index + 1 := UInt32.ofNat_add (index.val + 1) 1
    obtain ⟨final, rest, keptRest, result⟩ := refines code permits stack done
    have cost : 381 * (24 - index.val) = 381 + 381 * (24 - succ.val) := by dsimp [succ]; omega
    rw [cost, ← inc]
    exact ⟨final, (RV32Memory.run_append ran _).trans rest, kept.trans keptRest, result⟩
  · rename_i last
    have stop : ∀ i : Lane, ¬ i.val + 1 < 24 → lane i + 1 = 25 := by decide +kernel
    rw [stop index last, chiF, dite_eq_right (by decide), show 381 * (24 - index.val) = 381 by omega]
    exact ⟨next, ran, kept, done⟩
termination_by 24 - index.val
decreasing_by omega

def resume (current : Buf) :=
  LaneResume.afterPermute (roundsF (st current 0 (ld current 0 (by decide) ^^^ rcF 0) (by decide)) 1)

def Linked (regs : Frame.Regs) (input : Buf) (final : Machine) :=
  let scratch := trp (ThetaWrite.written (RoundsStart.absorbed input)) 1
  ChiSave.Exit (sp regs) (chiF scratch 0) final ∧ ChiSpills.Saved (sp regs) final.data (chiF scratch 0) ∧
    resume (LaneResume.snapshot final.data) = keygenF input

theorem advance {fetch : Fetch} (code : Code fetch) {allowed : Writable}
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : Stack allowed regs)
    {input : Buf} {mid : Machine} (ready : ChiWrite.Linked regs input mid) :
    ∃ final, RV32Memory.run fetch allowed 9144 mid = some final ∧
      Kept (sp regs) mid.data final.data ∧ Linked regs input final := by
  obtain ⟨first, keygen⟩ := ready
  obtain ⟨final, ran, kept, exit⟩ := refines code permits stack (initial first)
  refine ⟨final, ran, kept, ?_, ChiSpills.recover stack first kept, ?_⟩
  · rw [chiF, dite_eq_left (by decide)]
    exact exit
  obtain ⟨_, _, _, _, _, _, _, _, _, rep, _⟩ := first
  rw [LaneResume.recover rep] at keygen
  rw [LaneResume.recover exit.2.2.2.2]
  exact keygen

end LeanKey.Machine.ChiSweep

#print axioms LeanKey.Machine.ChiSweep.step
#print axioms LeanKey.Machine.ChiSweep.refines
#print axioms LeanKey.Machine.ChiSweep.advance
