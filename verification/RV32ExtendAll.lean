import verification.RV32ExtendStep
import verification.RV32ExtendExit

set_option autoImplicit false
set_option maxRecDepth 3500

namespace LeanKey.Machine.ExtendAll

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast KeygenKeep ExtendRound

theorem intact {caller : Frame.Regs} {before after : RV32Memory.Bytes} (pos : KeygenFrame.sp caller = top)
    (same : Above (KeygenFrame.saved caller before) after) : ExtendExit.Intact top after caller := by
  have word (addr : UInt32) (bounds : top ≤ addr ∧ top ≤ addr+1 ∧ top ≤ addr+2 ∧ top ≤ addr+3) :
      RV32Word.load after addr = RV32Word.load (KeygenFrame.saved caller before) addr :=
    RV32Word.load_congr (same _ bounds.1) (same _ bounds.2.1) (same _ bounds.2.2.1) (same _ bounds.2.2.2)
  unfold ExtendExit.Intact
  simp (disch := decide +kernel) only [word]
  unfold KeygenFrame.saved
  rw [pos]
  generalize top = start
  have zero (data : RV32Memory.Bytes) (value : UInt32) : RV32Word.store data start value =
      RV32Word.store data (start + 0) value := by rw [UInt32.add_zero]
  rw [zero]
  simp (disch := decide +kernel) only [XorFrame.load_other, RV32Word.load_store, and_self]

structure Exit (caller : Frame.Regs) (buf : Buf) (final : Machine) : Prop where
  pc : final.cpu.pc = caller 1 &&& 0xfffffffe
  base : final.cpu.regs 10 = Wipe.base
  stack : final.cpu.regs 2 = caller 2
  abi : SpongeReturn.Restored final.cpu.regs caller
  rep : Frame.Represents final.data buf

theorem chain : ∀ index : Fin 8, index.val.toUInt32 < 8 ∧
    (index.val < 7 → hashLink index = addrPC (index + 1) ∧
      index.val.toUInt32 + 1 = (index + 1).val.toUInt32 ∧ (index + 1).val = index.val + 1) := by decide +kernel

theorem loop {fetch rom : Fetch} (code : ExtendStep.Code fetch) (short : ExtendSponge.Short fetch rom)
    (protectedBytes : ∀ addr, rom addr ≠ none → Frame.sampleRam addr = false) (pop : ExtendExit.Code fetch)
    {index : Fin 8} {buf : Buf} {mid : Machine} (ready : ExtendStep.Ready index buf mid)
    {caller : Frame.Regs} (position : KeygenFrame.sp caller = top) {before : RV32Memory.Bytes}
    (saved : Above (KeygenFrame.saved caller before) mid.data) (kept : Stable caller mid.cpu.regs) :
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps mid = some final ∧
      Exit caller (extendRoot buf index.val.toUInt32) final ∧ Above mid.data final.data := by
  obtain ⟨cost, out, body, returned, arena, ptr, stack, anchor, output, high, live⟩ :=
    ExtendStep.run code short protectedBytes ready
  rw [extendRoot, dite_eq_left (chain index).1]
  by_cases more : index.val < 7
  · obtain ⟨link, inc, next⟩ := (chain index).2 more
    have entry : ExtendStep.Ready (index + 1) (hashAt (ExtendStep.prepared index buf) 700 76 610) out :=
      ⟨returned.trans link, arena, ptr, stack, fun _ => anchor, output⟩
    obtain ⟨steps, final, rest, exit, same⟩ := loop code short protectedBytes pop entry position
      (saved.trans high) (kept.trans live)
    rw [inc]
    exact ⟨_, final, (mapped_append body steps).trans rest, exit, high.trans same⟩
  · have last : index = 7 := by apply Fin.ext; change index.val = 7; omega
    subst index
    change out.cpu.pc = 0x600737ac at returned
    have access : KeygenFrame.Accessible Frame.sampleRam caller := by
      unfold KeygenFrame.Accessible; rw [position]; decide +kernel
    have apart : KeygenFrame.Separate caller := by
      unfold KeygenFrame.Separate; rw [position]; exact keygen_stack_witness.2
    have frame := intact position (saved.trans high)
    obtain ⟨final, tail, pc, base, sp, abi, rep, same⟩ := ExtendExit.run pop code.seed.block.clear.runtime
      Frame.stack_witness.2.2.1 out.cpu.regs caller (arena.trans ptr.symm) (stack.trans position.symm)
      access apart out.data _ output (by rw [stack]; exact frame) (kept.trans live)
    rw [← returned] at tail
    rw [extendRoot, dite_eq_right (by decide)]
    exact ⟨_, final, (mapped_append body 335).trans (lift_mapped tail rom), ⟨pc, base, sp, abi, rep⟩,
      high.trans (fun addr above => same addr (UInt32.le_trans (by decide) above))⟩
termination_by 8 - index.val
decreasing_by rw [((chain index).2 more).2.2]; omega

structure Returned (regs : Frame.Regs) (data : RV32Memory.Bytes) (input : Buf) (final : Machine) : Prop where
  pc : final.cpu.pc = KeygenCall.link
  arena : final.cpu.regs 10 = Wipe.base
  ptr : final.cpu.regs 8 = Wipe.base
  stack : final.cpu.regs 2 = FinishFrame.sp regs
  rep : Frame.Represents final.data (keygenF input)
  frame : ∃ caller, KeygenEntry regs data input caller ∧ SpongeReturn.Restored final.cpu.regs caller.cpu.regs ∧
    Above (KeygenFrame.saved caller.cpu.regs caller.data) final.data

theorem run {fetch rom : Fetch} (code : ExtendStep.Code fetch) (short : ExtendSponge.Short fetch rom)
    (protectedBytes : ∀ addr, rom addr ≠ none → Frame.sampleRam addr = false) (pop : ExtendExit.Code fetch)
    {regs : Frame.Regs} (layout : regs 2 = 0x611ffff0) {data : RV32Memory.Bytes} {input : Buf} {mid : Machine}
    (ready : LevelsAll.Returned regs input mid) (saved : Saved regs data input mid) :
    ∃ steps final, mappedRun fetch rom Frame.sampleRam steps mid = some final ∧ Returned regs data input final := by
  obtain ⟨pc, arena, stack, rep, source, ptr, _⟩ := ready
  have position : mid.cpu.regs 2 = top := by
    rw [stack]; simp [Address.caller, KeygenFrame.pushed, KeygenFrame.sp, FinishFrame.pushed, FinishFrame.sp, layout, top]
  obtain ⟨cost, out, seed, entry, base, value, sp, output, high, stableRegs⟩ :=
    ExtendSeed.run code.seed short protectedBytes pc arena ptr position rep
  obtain ⟨caller, original, above, kept⟩ := saved
  have callerTop : KeygenFrame.sp caller.cpu.regs = top := by
    rw [KeygenFrame.sp, original.2.2.2.2.1, FinishFrame.sp, layout]; rfl
  have start : ExtendStep.Ready 0 (ExtendSeed.expanded (LevelsAll.tree 0 (LevelsEntry.leaves input))) out :=
    ⟨entry, base, value, sp, fun nz => False.elim (nz rfl), output⟩
  obtain ⟨steps, final, rest, exit, same⟩ := loop code short protectedBytes pop start callerTop
    (above.trans high) (kept.trans stableRegs)
  obtain ⟨returned, result, restoredSp, abi, represented⟩ := exit
  rw [original.2.1] at returned
  rw [LaneResume.recover rep] at source
  refine ⟨_, final, (mapped_append seed steps).trans rest, returned, result, abi.2.1.trans original.2.2.2.1,
    restoredSp.trans original.2.2.2.2.1, ?_, caller, original, abi, above.trans (high.trans same)⟩
  rw [← source]
  exact represented

end LeanKey.Machine.ExtendAll

#print axioms LeanKey.Machine.ExtendAll.intact
#print axioms LeanKey.Machine.ExtendAll.chain
#print axioms LeanKey.Machine.ExtendAll.loop
#print axioms LeanKey.Machine.ExtendAll.run
