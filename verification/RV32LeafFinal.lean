import verification.RV32LeafChains
import verification.RV32LeafPublicCopy
import verification.RV32LeafHashCall

set_option autoImplicit false

namespace LeanKey.Machine.LeafFinal

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def Returned (regs : Frame.Regs) (input : Buf) (final : Machine) : Prop :=
  final.cpu.pc = 0x6006a2e2 ∧ final.cpu.regs 10 = Wipe.base ∧
  Frame.Represents final.data (LaneResume.snapshot final.data) ∧
  LeavesEntry.afterChains (LaneResume.snapshot final.data) = keygenF input ∧
  ∃ caller, LeafChains.Linked regs input caller ∧ final.cpu.regs 2 = caller.cpu.regs 2 ∧
    SpongeReturn.Restored final.cpu.regs caller.cpu.regs ∧
    ∀ addr, 0x611fff80 ≤ addr → final.data addr = caller.data addr

def src := Region.mk' 3200 688 (by decide) (by decide)
def dst := Region.mk' 28648 18 (by decide) (by decide)

def afterHash (leaf : Buf) :=
  let leaves := leavesF leaf 2 0 28648 1024 1
  let root := levelsF leaves 2 0 28648 1024 10 0
  extendRoot (shakeAt (copy (address root 2 0 8 0 0 0) 400 740 32) 700 72 3900 144) 0

def Args (live : Frame.Regs) : Prop :=
  live 1 = 0x6006a814 ∧ live 10 = 1 ∧ live 11 = src.off ∧ live 12 = src.len ∧
  live 13 = dst.off ∧ live 14 = dst.len ∧ live 15 = Wipe.base

def Entered (regs : Frame.Regs) (input : Buf) (final : Machine) : Prop :=
  final.cpu.pc = SpongeFrame.entry ∧ Args final.cpu.regs ∧ final.cpu.regs 2 = LeavesEntry.sp regs ∧
  Frame.Represents final.data (LaneResume.snapshot final.data) ∧
  afterHash (sponge 1 src dst (LaneResume.snapshot final.data)) = keygenF input ∧
  ∃ prior, Returned regs input prior ∧ ∀ addr, 0x611fff80 ≤ addr → final.data addr = prior.data addr

private theorem slot {regs input mid} (returned : Returned regs input mid)
    (position : LeavesEntry.sp regs = 0x611fff80) :
    RV32Word.load mid.data (LeavesEntry.sp regs + 8) = 0xffff0011 := by
  obtain ⟨_, _, _, _, caller, linked, _, _, h0⟩ := returned
  obtain ⟨_, _, _, _, _, seed, seedReturn, h1⟩ := linked
  obtain ⟨_, _, _, _, _, entered, seedEntry, _, h2⟩ := seedReturn
  obtain ⟨_, _, _, _, _, copied, copyEntry, h3⟩ := seedEntry
  obtain ⟨_, _, _, _, _, prior, args, _, h4⟩ := copyEntry
  obtain ⟨_, _, _, _, _, _, _, stored⟩ := args
  rw [position] at stored ⊢
  rw [← stored]
  apply RV32Word.load_congr
  all_goals rw [h0 _ (by decide), h1 _ (by rw [position]; decide), h2 _ (by decide),
    h3 _ (by decide), h4 _ (by rw [position]; decide)]

structure Code (fetch : Fetch) : Prop where
  third : LeafCalls.ThirdAddress.Code fetch
  address : Address.Code fetch
  copy : ∀ i : Fin 40, LeafPublicCopy.Code fetch i
  hash : LeafHashCall.Code fetch

theorem advance {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {regs : Frame.Regs} (top : regs 2 = 0x611ffff0) {input : Buf} {mid : Machine}
    (returned : Returned regs input mid) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam 1303 mid = some final ∧ Entered regs input final := by
  have position : LeavesEntry.sp regs = 0x611fff80 := by
    simp [LeavesEntry.sp, Address.caller, KeygenFrame.pushed, KeygenFrame.sp, FinishFrame.pushed, FinishFrame.sp, top]
  have saved := slot returned position
  have witness := returned
  obtain ⟨pc, base, rep, source, caller, linked, stack, restored, _⟩ := returned
  obtain ⟨_, ⟨_, _, _, _, ptr, context⟩, callerSp, _⟩ := linked
  obtain ⟨_, _, r9, _, r19, r20, r21, _, r23, _, r25, r26, r27⟩ := restored
  have call := LeafCalls.ThirdAddress.run code.third Frame.sampleRam mid.cpu.regs mid.data
  rw [← pc] at call
  let prior : Machine := ⟨⟨0x60065a6c, LeafCalls.ThirdAddress.registers mid.cpu.regs⟩, mid.data⟩
  have permits := Frame.stack_witness.2.2.1
  obtain ⟨last, data, body, abi, output, high⟩ :=
    LeavesEntry.invoke code.address permits (LeavesEntry.witness regs top) prior rfl rep
      (stack.trans callerSp) base (r19.trans context.tree)
  change Frame.Represents data (address _ (mid.cpu.regs 20) (mid.cpu.regs 19) 1 (mid.cpu.regs 25) 0 0) at output
  rw [r20, context.layer, r19, context.tree, r25, context.leaf] at output
  have kept := abi.2.2.2
  have sp := (kept 2 (by decide)).trans (stack.trans callerSp)
  have lastSp := sp.trans position
  have lastDst := (kept 21 (by decide)).trans (r21.trans context.dst)
  obtain ⟨live, mem, copyRun, live9, _, stable, arena, above, sum⟩ := LeafPublicCopy.run
    code.copy runtime permits last (abi.2.2.1.trans (r9.trans ptr))
    ((kept 26 (by decide)).trans (r26.trans context.base)) (by rw [lastSp]; decide) data _ output
  have word : RV32Word.load data (last 2 + 8) = 0xffff0011 := by
    rw [sp, ← saved]
    apply RV32Word.load_congr
    all_goals apply high; rw [position]; decide
  have s := sum (by rw [lastSp]; unfold LeafPublicCopy.StackAbove; decide +kernel)
  have liveDst := (stable 21 (by decide) (by decide) (by decide) (by decide)).trans lastDst
  have limit := (stable 27 (by decide) (by decide) (by decide) (by decide)).trans
    ((kept 27 (by decide)).trans (r27.trans context.limit))
  rw [word, lastDst] at s
  have hash := LeafHashCall.first code.hash Frame.sampleRam live mem 0xffff0011
    (by rw [s, liveDst]) rfl liveDst limit
  rw [show prior.cpu.regs 1 = 0x6006a2f6 from rfl] at body
  have addressed := (RV32Memory.run_append call 564).trans body
  have copied := (RV32Memory.run_append addressed 722).trans copyRun
  have ready := (RV32Memory.run_append copied 9).trans hash
  have chunk := (stable 23 (by decide) (by decide) (by decide) (by decide)).trans
    ((kept 23 (by decide)).trans (r23.trans context.chunk))
  refine ⟨_, ready, rfl, ⟨rfl, rfl, chunk, rfl, liveDst, rfl, live9⟩,
    (stable 2 (by decide) (by decide) (by decide) (by decide)).trans sp, ?_, ?_, mid, witness, ?_⟩
  · change Frame.Represents mem (LaneResume.snapshot mem)
    rw [LaneResume.recover arena]; exact arena
  · change afterHash (sponge 1 src dst (LaneResume.snapshot mem)) = _
    rw [LaneResume.recover arena]
    exact source
  · intro addr h
    exact (above addr (UInt32.le_trans (by decide) h)).trans (high addr (position.symm ▸ h))

end LeanKey.Machine.LeafFinal

#print axioms LeanKey.Machine.LeafFinal.Returned
#print axioms LeanKey.Machine.LeafFinal.advance
