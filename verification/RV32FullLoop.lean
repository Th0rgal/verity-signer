import verification.RV32FullFirst
import verification.RV32FullLast
import verification.RV32FullNext
import verification.RV32Loop

set_option autoImplicit false

namespace LeanKey.Machine.FullLoop

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast FullEntry

structure Code (fetch : Fetch) : Prop where
  header : LoopReadStart.Code fetch
  loads : LoopByte.Layout fetch
  gate : LoopReadGate.Code fetch
  first : FullFirst.Code fetch
  last : FullLast.Code fetch
  pack : FullPack.Code fetch
  xorBlock : LoopXor.Code fetch
  stores : LoopStores.Code fetch
  back : LoopBack.Code fetch
  runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes

theorem read {fetch : Fetch} (code : Code fetch) {block : Fin 5} {lane : UInt32} (active : lane < 17)
    {buf : Buf} {mid : Machine} (ready : Ready block lane buf mid) :
    ∃ regs data, RV32Memory.run fetch LeafSeed.inner 220 mid = some ⟨⟨0x60064d4e, regs⟩, data⟩ ∧
      FullCombine.Input block lane buf regs data ∧ LoopFrame.Kept top mid.data data := by
  obtain ⟨start, rep⟩ := FullRead.run code.header code.loads code.gate code.runtime active ready
  have live := FullLive.registers ready
  have slots := FullLive.slots ready
  obtain ⟨early, ran, next, same, b0, b1, b2⟩ := FullFirst.run code.first code.runtime active
    (block := block) (live := (FullRead.result block lane buf mid).cpu.regs)
    ⟨live.stack, live.zero, live.offset, live.ptr, live.src, live.len, live.pos⟩ slots.len rep
  let data := FullFirst.saved (FullRead.result block lane buf mid).data block lane buf
  have frame : FullLive.Slots block lane buf data := FullLive.spills slots _ _ _
  obtain ⟨endRun, bytes, sp, ptr, last, state0, src, pos, state2, state1⟩ := FullLast.run code.last code.runtime
    active (block := block) (l := early) ⟨next.stack, next.zero, next.pos, next.src, next.ptr⟩ frame.len same
  have prior := (RV32Memory.run_append start 59).trans ran
  have stack := sp.trans next.stack
  refine ⟨_, data, (RV32Memory.run_append prior 73).trans endRun, ⟨same, stack, ptr.trans next.ptr,
    last.trans (next.x19.trans live.last), src.trans next.src, pos.trans next.pos,
    state0.trans (next.x20.trans live.state0), state1.trans (next.x27.trans live.state1),
    state2.trans (next.x26.trans live.state2), frame, bytes, ?_⟩, ?_⟩
  · constructor <;> unfold FullPack.word <;> rw [stack]
    · exact b0
    · exact b1
    · exact b2
  · intro slot lo hi
    simp (disch := decide) only [data, FullFirst.saved, FullRead.result, LoopReadSlots.before_eq,
      LoopReadStart.saved, ready.stack, XorFrame.load_other _ _ _ _ _ (LoopFrame.separate lo hi _)]

theorem step {fetch : Fetch} (code : Code fetch) {block : Fin 5} {lane : UInt32} (active : lane < 17)
    {buf : Buf} {mid : Machine} (ready : Ready block lane buf mid) :
    let updated := FullWrite.updated block lane buf active
    ∃ final, RV32Memory.run fetch LeafSeed.inner 369 mid = some final ∧ LoopFrame.Kept top mid.data final.data ∧
      (if lane < 16 then Ready block (lane + 1) updated final else lane = 16 ∧ FullNext.Done updated final) := by
  obtain ⟨regs, data, prefixRun, input, kept⟩ := read code active ready
  obtain ⟨packed, output⟩ := FullCombine.pack code.pack code.runtime active input
  obtain ⟨written, stores, next, preserved⟩ := FullWrite.advance code.xorBlock code.stores code.runtime active
    input.rep input.frame output
  obtain ⟨final, tail, same, branch⟩ := FullNext.advance code.back active next
  have combined := (RV32Memory.run_append prefixRun 38).trans packed
  have body := (RV32Memory.run_append combined 100).trans stores
  exact ⟨final, (RV32Memory.run_append body 11).trans tail, by rw [same]; exact LoopFrame.trans kept preserved, branch⟩

def Iteration (fetch : Fetch) (phase : Phase) (cost : Nat) :=
  ∀ {lane : UInt32} (active : lane < 17), 0 < lane → ∀ {buf : Buf} {mid : Machine}, Ready phase lane buf mid →
    let updated := FullWrite.updated phase lane buf active
    ∃ final, RV32Memory.run fetch LeafSeed.inner cost mid = some final ∧ LoopFrame.Kept top mid.data final.data ∧
      (if lane < 16 then Ready phase (lane + 1) updated final else lane = 16 ∧ FullNext.Done updated final)

theorem iterate {fetch : Fetch} {phase : Phase} {cost : Nat} (body : Iteration fetch phase cost)
    {lane : UInt32} (active : lane < 17) (positive : 0 < lane)
    {buf : Buf} {mid : Machine} (ready : Ready phase lane buf mid) :
    ∃ final, RV32Memory.run fetch LeafSeed.inner (cost * (17 - lane.toNat)) mid = some final ∧
      Loop.Exit top (xorLanes LeafFinal.src 1 phase.finalBlock phase.offset buf lane) final ∧
      LoopFrame.Kept top mid.data final.data := by
  obtain ⟨next, ran, kept, branch⟩ := body active positive ready
  rw [xorLanes, dite_eq_left active]
  by_cases more : lane < 16
  · rw [ite_eq_left more] at branch
    have small : lane.toNat < 16 := more
    have inc : (lane + 1).toNat = lane.toNat + 1 := by
      rw [UInt32.toNat_add]; change (lane.toNat + 1) % 4294967296 = _
      exact Nat.mod_eq_of_lt (by omega)
    have valid : lane + 1 < 17 := by change (lane + 1).toNat < 17; omega
    have pos : 0 < lane + 1 := by change 0 < (lane + 1).toNat; omega
    obtain ⟨final, rest, exit, tailKept⟩ := iterate body valid pos branch
    rw [show 17 - lane.toNat = 1 + (17 - (lane + 1).toNat) by omega, Nat.mul_add, Nat.mul_one]
    exact ⟨final, (RV32Memory.run_append ran _).trans rest, exit, LoopFrame.trans kept tailKept⟩
  · rw [ite_eq_right more] at branch
    obtain ⟨rfl, exit⟩ := branch
    rw [xorLanes, dite_eq_right (by decide), show 17 - (16 : UInt32).toNat = 1 by decide, Nat.mul_one]
    exact ⟨next, ran, exit, kept⟩
termination_by 17 - lane.toNat
decreasing_by omega

theorem refines {fetch : Fetch} (code : Code fetch) {block : Fin 5} {lane : UInt32} (active : lane < 17)
    (positive : 0 < lane)
    {buf : Buf} {mid : Machine} (ready : Ready block lane buf mid) :
    ∃ final, RV32Memory.run fetch LeafSeed.inner (369 * (17 - lane.toNat)) mid = some final ∧
      Loop.Exit top (xorLanes LeafFinal.src 1 false (WholeRead.offset block) buf lane) final ∧
      LoopFrame.Kept top mid.data final.data := by
  exact iterate (cost := 369) (fun valid _ => step code valid) active positive ready

end LeanKey.Machine.FullLoop

#print axioms LeanKey.Machine.FullLoop.read
#print axioms LeanKey.Machine.FullLoop.step
#print axioms LeanKey.Machine.FullLoop.iterate
#print axioms LeanKey.Machine.FullLoop.refines
