import verification.RV32LeafFinal

set_option autoImplicit false

namespace LeanKey.Machine.WholeCall

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def Code (fetch : Fetch) :=
  fetchInst fetch 0x6006577a = some (.immediate 10 0 136) ∧
  fetchInst fetch 0x6006577e = some (.li 9 0) ∧
  fetchInst fetch 0x60065780 = some (.branch true 22 10 74) ∧
  fetchInst fetch 0x60065784 = some (.li 9 0) ∧
  fetchInst fetch 0x60065786 = some (.immediate 10 0 Wipe.base) ∧
  fetchInst fetch 0x6006578a = some (.immediate 19 10 0) ∧
  fetchInst fetch 0x6006578e = some (.immediate 10 22 0xffffff78) ∧
  fetchInst fetch 0x60065792 = some (.immediate 23 0 135)

instance (fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def Invoke (fetch : Fetch) :=
  fetchInst fetch 0x60065796 = some (.compact .add 8 0 10) ∧
  fetchInst fetch 0x60065798 = some (.compact .add 10 0 21) ∧
  fetchInst fetch 0x6006579a = some (.compact .add 11 0 22) ∧
  fetchInst fetch 0x6006579c = some (.compact .add 12 0 20) ∧
  fetchInst fetch 0x6006579e = some (.li 13 0) ∧
  fetchInst fetch 0x600657a0 = some (.compact .add 14 0 9) ∧
  fetchInst fetch 0x600657a2 = some (.compact .add 15 0 19) ∧
  fetchInst fetch 0x600657a4 = some (.li 16 0) ∧
  fetchInst fetch 0x600657a6 = some (.auipc 1 0xfffff000) ∧
  fetchInst fetch 0x600657aa = some (.jalr 1 1 0xfffff948)

instance (fetch) : Decidable (Invoke fetch) := by unfold Invoke; infer_instance

def Args (regs : Frame.Regs) (offset : UInt32) :=
  regs 1 = 0x600657ae ∧ regs 10 = LeafFinal.src.off ∧ regs 11 = LeafFinal.src.len ∧ regs 12 = 1 ∧
  regs 13 = 0 ∧ regs 14 = offset ∧ regs 15 = Wipe.base ∧ regs 16 = 0

theorem setup {fetch : Fetch} (code : Code fetch) (regs : Frame.Regs) (large : 136 ≤ regs 22) :
    ∃ last, RV32Leaf.run fetch 8 ⟨0x6006577a, regs⟩ = some ⟨0x60065796, last⟩ ∧
      last 9 = 0 ∧ last 10 = regs 22 - 136 ∧ last 19 = Wipe.base ∧ last 23 = 135 ∧
      last 2 = regs 2 ∧ last 18 = regs 18 ∧ last 20 = regs 20 ∧ last 21 = regs 21 ∧
      last 22 = regs 22 ∧ last 24 = regs 24 := by
  obtain ⟨size, init, test, zero, base, save, rest, bound⟩ := code
  rw [run_next size, run_next init, run_next test]
  simp [execute, State.read, State.write, UInt32.not_lt.mpr large]
  rw [run_next zero, run_next base, run_next save, run_next rest, run_next bound]
  simp [RV32Leaf.run, execute, State.read, State.write]
  rw [UInt32.sub_eq_add_neg]; rfl

theorem invoke {fetch : Fetch} (code : Invoke fetch) (regs : Frame.Regs) :
    ∃ last, RV32Leaf.run fetch 10 ⟨0x60065796, regs⟩ = some ⟨0x600640ee, last⟩ ∧
      last 1 = 0x600657ae ∧ last 8 = regs 10 ∧ last 9 = regs 9 ∧ last 10 = regs 21 ∧
      last 11 = regs 22 ∧ last 12 = regs 20 ∧ last 13 = 0 ∧ last 14 = regs 9 ∧ last 15 = regs 19 ∧
      last 16 = 0 ∧ Preserved regs last := by
  obtain ⟨save, src, len, tag, flag, offset, base, lane, upper, jump⟩ := code
  rw [run_next save, run_next src, run_next len, run_next tag, run_next flag,
    run_next offset, run_next base, run_next lane, run_next upper, run_next jump]
  simp [RV32Leaf.run, execute, State.read, State.write, Op.eval]
  provePreserved

structure Ready (regs : Frame.Regs) (input : Buf) (final : Machine) : Prop where
  pc : final.cpu.pc = 0x600640ee
  args : Args final.cpu.regs 0
  stack : final.cpu.regs 2 = 0x611fff30
  remaining : final.cpu.regs 8 = 552
  offset : final.cpu.regs 9 = 0
  dst : final.cpu.regs 18 = 28648
  tag : final.cpu.regs 20 = 1
  src : final.cpu.regs 21 = 3200
  len : final.cpu.regs 22 = 688
  threshold : final.cpu.regs 23 = 135
  output : final.cpu.regs 24 = 18
  origin : ∃ caller, LeafFinal.Entered regs input caller ∧
    Frame.Represents final.data (zeroF (LaneResume.snapshot caller.data) 0) ∧
    final.data = SpongeClear.cleared caller.cpu.regs caller.data ∧
    SpongeFrame.Accessible Frame.sampleRam caller.cpu.regs ∧ SpongeFrame.Separate caller.cpu.regs ∧
    SpongeFrame.sp caller.cpu.regs = 0x611fff30

theorem enter {fetch : Fetch} (clear : SpongeClear.Code fetch) (gate : Code fetch) (call : Invoke fetch)
    {regs : Frame.Regs} (layout : regs 2 = 0x611ffff0) {input : Buf} {caller : Machine}
    (entry : LeafFinal.Entered regs input caller) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam 2456 caller = some final ∧ Ready regs input final := by
  have witness := entry
  obtain ⟨pc, ⟨_, tag, src, len, dst, size, ptr⟩, position, rep, _⟩ := entry
  have stack : SpongeFrame.sp caller.cpu.regs = 0x611fff30 := by
    simp [SpongeFrame.sp, position, LeavesEntry.sp, Address.caller, KeygenFrame.pushed,
      KeygenFrame.sp, FinishFrame.pushed, FinishFrame.sp, layout]
  have access : SpongeFrame.Accessible Frame.sampleRam caller.cpu.regs := by
    unfold SpongeFrame.Accessible; rw [stack]; decide +kernel
  have apart : SpongeFrame.Separate caller.cpu.regs := by
    intro off _ small
    rw [stack, UInt32.le_iff_toNat_le, UInt32.toNat_add]
    change off.toNat < 80 at small
    simp only [Wipe.limit, UInt32.reduceToNat]; omega
  obtain ⟨mid, ran, ready, output⟩ := SpongeClear.refines clear _ Frame.stack_witness.2.2.1
    caller.cpu.regs caller.data access apart _ rep ptr
  rw [← pc] at ran
  obtain ⟨sp, _, _, _, dom, source, count, dest, length⟩ := ready
  obtain ⟨next, init, zero, rest, base, threshold, top, r18, r20, r21, r22, r24⟩ :=
    setup gate mid (by rw [count, len]; decide)
  obtain ⟨last, body, link, saved, index, arg, bytes, domain, flag, start, arena, lane, kept⟩ := invoke call next
  have through := (RV32Memory.run_append ran 8).trans (lift_run init _ _)
  have same (reg : Reg) (lo : 18 ≤ reg) (hi : reg ≤ 27) := kept reg (.inr (.inr (.inr ⟨lo, hi⟩)))
  refine ⟨_, (RV32Memory.run_append through 10).trans (lift_run body _ _), rfl,
    ⟨link, arg.trans (r21.trans (source.trans src)), bytes.trans (r22.trans (count.trans len)),
      domain.trans (r20.trans (dom.trans tag)), flag, start.trans zero, arena.trans base, lane⟩,
    (kept 2 (.inl rfl)).trans (top.trans (sp.trans stack)), ?_, index.trans zero,
    (same 18 (by decide) (by decide)).trans (r18.trans (dest.trans dst)),
    (same 20 (by decide) (by decide)).trans (r20.trans (dom.trans tag)),
    (same 21 (by decide) (by decide)).trans (r21.trans (source.trans src)),
    (same 22 (by decide) (by decide)).trans (r22.trans (count.trans len)),
    (same 23 (by decide) (by decide)).trans threshold,
    (same 24 (by decide) (by decide)).trans (r24.trans (length.trans size)),
    caller, witness, output, rfl, access, apart, stack⟩
  change last 8 = 552
  rw [saved, rest, count, len]; rfl

end LeanKey.Machine.WholeCall

#print axioms LeanKey.Machine.WholeCall.setup
#print axioms LeanKey.Machine.WholeCall.invoke
#print axioms LeanKey.Machine.WholeCall.enter
