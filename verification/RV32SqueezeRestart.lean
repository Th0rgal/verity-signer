import verification.RV32SqueezeLoop
import verification.RV32SqueezeCycle
import verification.RV32SqueezePermute

set_option autoImplicit false

namespace LeanKey.Machine.SqueezeRestart

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast SqueezeState SqueezeLoop
open SqueezeEntry (sp Stack)

structure Code (fetch rom : Fetch) : Prop where
  cycle : SqueezeCycle.Code fetch
  finish : SqueezeCycle.MoveCode fetch
  resume : SqueezeCycle.ResumeCode fetch
  push : RoundsFrame.Code fetch
  setup : RoundsSetup.Code fetch
  rounds : Permutation.Code fetch rom
  pop : RoundsReturn.Code fetch

structure Space (rom : Fetch) (allowed narrow : Writable) (regs : Frame.Regs) : Prop where
  stack : Stack allowed regs
  inner : RoundsStack.Stack narrow regs
  permits : Wipe.Permits narrow
  safe : RhoTable.Protected narrow
  constants : IotaTable.Protected narrow
  subset : ∀ addr, narrow addr = true → allowed addr = true
  outside : ∀ addr, sp regs ≤ addr → narrow addr = false
  protectedBytes : ∀ addr, rom addr ≠ none → allowed addr = false
  room : (sp regs).toNat + 24 ≤ 4294967296

theorem keepWords {top : UInt32} {before after : RV32Memory.Bytes} {dst : Region}
    (room : top.toNat + 24 ≤ 4294967296) (same : ∀ addr, top ≤ addr → after addr = before addr)
    (words : Words top dst before) : Words top dst after := by
  have load (off : UInt32) (limit : off ≤ 20) : RV32Word.load after (top + off) = RV32Word.load before (top + off) := by
    have eq (delta : UInt32) (small : delta < 4) : after (top + off + delta) = before (top + off + delta) := by
      apply same
      change off.toNat ≤ 20 at limit
      change delta.toNat < 4 at small
      rw [UInt32.le_iff_toNat_le, UInt32.toNat_add, UInt32.toNat_add]
      omega
    apply RV32Word.load_congr
    · simpa only [UInt32.add_zero] using eq 0 (by decide)
    all_goals exact eq _ (by decide)
  exact ⟨(load 12 (by decide)).trans words.count, (load 16 (by decide)).trans words.length,
    (load 20 (by decide)).trans words.limit⟩

theorem finish {fetch rom : Fetch} (code : Code fetch rom) {allowed : Writable} {regs : Frame.Regs}
    (stack : Stack allowed regs) {j : UInt32} {dst : Region} {buf : Buf} {mid : Machine}
    (ready : Boundary (sp regs) dst j buf mid) (done : ¬ j + 1 < dst.len) :
    ∃ final, mappedRun fetch rom allowed 3 mid = some final ∧ Exit (sp regs) buf final := by
  have last := SqueezeCycle.finish code.cycle allowed mid.cpu.regs mid.data
    (by rw [ready.stack]; exact stack.words 0) (by rw [ready.stack, ready.words.count, ready.count]; exact done)
  rw [← ready.pc] at last
  have move := reg_next (state := (⟨⟨0x60065952, SqueezeCycle.finishRegisters mid.cpu.regs mid.data⟩, mid.data⟩ : Machine))
    (allowed := allowed) (fuel := 0) _ code.finish
  refine ⟨_, lift_mapped ((RV32Memory.run_append last 1).trans move) rom, rfl, ready.stack, ?_, ready.rep⟩
  change 0 + mid.cpu.regs 18 = _
  rw [UInt32.zero_add, ready.base]

theorem restart {fetch rom : Fetch} (code : Code fetch rom) {allowed narrow : Writable} {regs : Frame.Regs}
    (space : Space rom allowed narrow regs) {j : UInt32} {dst : Region} {buf : Buf} {mid : Machine}
    (ready : Boundary (sp regs) dst j buf mid) (more : j + 1 < dst.len) :
    ∃ steps final, mappedRun fetch rom allowed steps mid = some final ∧
      Ready (sp regs) dst (j + 1) 0 (permute buf) final := by
  have jump := SqueezeCycle.run code.cycle allowed mid.cpu.regs mid.data
    (by rw [ready.stack]; exact space.stack.words 0) (by rw [ready.stack, ready.words.count, ready.count]; exact more)
  rw [← ready.pc] at jump
  let caller := SqueezeCycle.registers mid.cpu.regs
  have stack : caller 2 = sp regs := ready.stack
  obtain ⟨steps, out, body, returned, same⟩ := SqueezePermute.run code.push code.setup code.rounds code.pop
    space.safe space.constants space.permits space.inner caller mid.data buf ready.base rfl ready.rep stack
    (by rw [stack]; exact space.outside)
  have first := (mapped_append (lift_mapped jump rom) steps).trans (mappedRun_widen space.subset space.protectedBytes body)
  obtain ⟨pc, ptr, top, restored, rep⟩ := returned
  have pos := top.trans stack
  rw [stack] at same
  have words := keepWords space.room same ready.words
  obtain ⟨_, _, count, base, _, _, _, _, _, _, dest, _⟩ := restored
  have inc : out.cpu.regs 9 = j + 1 := count.trans ready.count
  have resume := SqueezeCycle.resumeRun code.resume allowed out.cpu.regs out.data
    (by rw [pos]; exact space.stack.words 1)
  have ne := SqueezeCycle.testValue_ne_one (live := out.cpu.regs) (data := out.data) (len := dst.len)
    (by rw [inc]; exact more) (by rw [pos, words.length, UInt32.zero_sub])
  rw [show caller 1 = 0x6006582c from rfl, show (0x6006582c : UInt32) &&& 0xfffffffe = 0x6006582c from rfl] at pc
  rw [← pc, ite_eq_right ne] at resume
  refine ⟨_, _, (mapped_append first 8).trans (lift_mapped resume rom), rfl, pos, congrArg (· + 1) inc,
    base.trans ready.base, ptr, rfl, ?_, more, words, rep⟩
  change out.cpu.regs 25 + 1 = _
  rw [dest.trans ready.dest, UInt32.add_assoc, UInt32.add_assoc]

end LeanKey.Machine.SqueezeRestart

#print axioms LeanKey.Machine.SqueezeRestart.keepWords
#print axioms LeanKey.Machine.SqueezeRestart.finish
#print axioms LeanKey.Machine.SqueezeRestart.restart
