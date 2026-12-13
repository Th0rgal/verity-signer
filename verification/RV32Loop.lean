import verification.RV32LoopWrite

set_option autoImplicit false

namespace LeanKey.Machine.Loop

open LeanNative LeanNative.RV32Leaf LeanKey.Fast LaneDispatch

structure Code (fetch : Fetch) : Prop where
  header : LoopReadStart.Code fetch
  loads : LoopByte.Layout fetch
  gate : LoopReadGate.Code fetch
  body : LoopCombined.Code fetch
  stores : LoopStores.Code fetch
  back : LoopBack.Code fetch

def cost (lane : UInt32) := 299 * (17 - lane.toNat) + 129 * (9 - lane.toNat)

def Exit (top : UInt32) (output : Buf) (final : RV32Memory.Machine) :=
  final.cpu.pc = 0x60064db2 ∧ Frame.Represents final.data output ∧ final.cpu.regs 2 = top ∧
    RV32Word.load final.data (top + 44) = Wipe.base

theorem step {fetch : Fetch} (code : Code fetch) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : EightBytes.Stack allowed regs)
    {lane : UInt32} {input : Buf} {mid : RV32Memory.Machine}
    (ready : LoopEntry.Ready (sp regs) lane input mid) (active : lane < 17) :
    let updated := LoopWrite.updateLane input lane active
    ∃ final, RV32Memory.run fetch allowed (if lane < 9 then 428 else 299) mid = some final ∧
      LoopFrame.Kept (sp regs) mid.data final.data ∧
      (if lane < 16 then LoopEntry.Ready (sp regs) (lane + 1) updated final
       else lane = 16 ∧ Exit (sp regs) updated final) := by
  obtain ⟨header, intact, _⟩ := LoopRead.run code.header code.loads code.gate code.body.runtime
    permits stack active ready
  have read : LoopRead.Ready (sp regs) lane input (LoopRead.result (sp regs) lane input mid) :=
    ⟨mid, ready, rfl, intact⟩
  obtain ⟨mixed, body, computed, k1⟩ := LoopCombined.advance code.body permits stack read active
  have apart : LaneSweep.Apart (sp regs) := stack.prior.prior.prior.prior.prior.first.inner.2.2.2.2.2
  obtain ⟨stored, write, next, k2⟩ := LoopWrite.advance code.stores code.body.runtime permits apart computed active
  obtain ⟨final, back, same, branch⟩ := LoopNext.advance code.back stack active next
  have ran := (RV32Memory.run_append header ((if lane < 9 then 161 else 32) + 90)).trans body
  have saved := (RV32Memory.run_append ran 78).trans write
  have full := (RV32Memory.run_append saved 11).trans back
  refine ⟨final, ?_, ?_, ?_⟩
  · split <;> rename_i test <;> simp only [test, ↓reduceIte] at full <;> exact full
  · rw [same]; exact LoopFrame.trans (LoopFrame.start ready) (LoopFrame.trans k1 k2)
  · split
    · rename_i more; rw [ite_eq_left more] at branch; exact branch
    · rename_i done
      rw [ite_eq_right done] at branch
      obtain ⟨last, pc, rep, top⟩ := branch
      obtain ⟨_, _, _, _, _, _, _, _, base, _⟩ := next
      exact ⟨last, pc, rep, top, by rw [same]; exact base⟩

theorem refines {fetch : Fetch} (code : Code fetch) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : EightBytes.Stack allowed regs)
    {lane : UInt32} {input : Buf} {mid : RV32Memory.Machine}
    (ready : LoopEntry.Ready (sp regs) lane input mid) (active : lane < 17) :
    ∃ final, RV32Memory.run fetch allowed (cost lane) mid = some final ∧
      Exit (sp regs) (xorLanes KeygenSponge.src 31 true 0 input lane) final ∧
      LoopFrame.Kept (sp regs) mid.data final.data := by
  obtain ⟨next, ran, kept, branch⟩ := step code permits stack ready active
  rw [xorLanes, dite_eq_left active]
  by_cases more : lane < 16
  · rw [ite_eq_left more] at branch
    have small : lane.toNat < 16 := more
    have inc : (lane + 1).toNat = lane.toNat + 1 := by
      rw [UInt32.toNat_add]; change (lane.toNat + 1) % 4294967296 = _
      exact Nat.mod_eq_of_lt (by omega)
    have valid : lane + 1 < 17 := by change (lane + 1).toNat < 17; omega
    obtain ⟨final, rest, exit, tailKept⟩ := refines code permits stack branch valid
    have sum : cost lane = (if lane < 9 then 428 else 299) + cost (lane + 1) := by
      unfold cost; rw [inc]; change _ = (if lane.toNat < 9 then _ else _) + _
      split <;> omega
    rw [sum]
    exact ⟨final, (RV32Memory.run_append ran _).trans rest, exit, LoopFrame.trans kept tailKept⟩
  · rw [ite_eq_right more] at branch
    obtain ⟨rfl, exit⟩ := branch
    rw [xorLanes, dite_eq_right (by decide)]
    exact ⟨next, ran, exit, kept⟩
termination_by 17 - lane.toNat
decreasing_by omega

end LeanKey.Machine.Loop

#print axioms LeanKey.Machine.Loop.step
#print axioms LeanKey.Machine.Loop.refines
