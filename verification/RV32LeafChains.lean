import verification.RV32LeafSeed

set_option autoImplicit false

namespace LeanKey.Machine.LeafChains

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast LeafCalls

def prepared (input : Buf) := address (LeafSeed.expanded input) 2 0 0 0 0 0

def Args (live : Frame.Regs) :=
  live 1 = 0x6006a2e2 ∧ live 10 = Wipe.base ∧ live 11 = 0 ∧ live 12 = 0 ∧
  live 9 = Wipe.base ∧ LeafSeed.Live live

def Linked (regs : Frame.Regs) (input : Buf) (final : Machine) :=
  final.cpu.pc = 0x600660ce ∧ Args final.cpu.regs ∧ final.cpu.regs 2 = LeavesEntry.sp regs ∧
  Frame.Represents final.data (prepared input) ∧ LeavesEntry.atChains (LaneResume.snapshot final.data) = keygenF input ∧
  ∃ prior, LeafSeed.Returned regs input prior ∧ ∀ addr, LeavesEntry.sp regs ≤ addr → final.data addr = prior.data addr

theorem live {regs : Frame.Regs} {input : Buf} {mid : Machine} (returned : LeafSeed.Returned regs input mid) :
    mid.cpu.regs 9 = Wipe.base ∧ LeafSeed.Live mid.cpu.regs := by
  obtain ⟨_, _, _, _, _, prior, entered, restored, _⟩ := returned
  obtain ⟨_, ⟨_, _, _, _, _, _, _, ptr, _, values⟩, _⟩ := entered
  obtain ⟨_, _, base, _, tree, layer, dst, _, chunk, _, leaf, addr, limit⟩ := restored
  exact ⟨base.trans ptr, tree.trans values.tree, layer.trans values.layer, dst.trans values.dst,
    chunk.trans values.chunk, leaf.trans values.leaf, addr.trans values.base, limit.trans values.limit⟩

theorem enter {fetch : Fetch} (call : SecondAddress.Code fetch) (code : Address.Code fetch)
    (chains : WotsChains.Code fetch) {allowed : Writable} (permits : Wipe.Permits allowed)
    {regs : Frame.Regs} (stack : LeavesEntry.Stack allowed regs) {input : Buf} {mid : Machine}
    (returned : LeafSeed.Returned regs input mid) :
    ∃ final, RV32Memory.run fetch allowed 577 mid = some final ∧ Linked regs input final := by
  have witness := returned
  obtain ⟨ptr, context⟩ := live returned
  obtain ⟨pc, base, top, rep, source, _⟩ := returned
  have setup := SecondAddress.run call allowed mid.cpu.regs mid.data
  rw [← pc] at setup
  let prior : Machine := ⟨⟨0x60065a6c, SecondAddress.registers mid.cpu.regs⟩, mid.data⟩
  obtain ⟨last, data, body, abi, output, above⟩ := LeavesEntry.invoke code permits stack prior rfl rep top base context.tree
  have result : Frame.Represents data (prepared input) := by
    change Frame.Represents data (address _ (mid.cpu.regs 20) (mid.cpu.regs 19) 0 (mid.cpu.regs 25) 0 0) at output
    rw [context.tree, context.layer, context.leaf] at output
    exact output
  rw [show prior.cpu.regs 1 = 0x6006a2d4 from rfl] at body
  have returnedRun := (RV32Memory.run_append setup 564).trans body
  have ran := (RV32Memory.run_append returnedRun 5).trans (WotsChains.run chains allowed last data)
  have addr := abi.2.2.1.trans ptr
  have kept := abi.2.2.2
  have next : LeafSeed.Live (WotsChains.registers last) := by
    exact ⟨(kept 19 (by decide)).trans context.tree, (kept 20 (by decide)).trans context.layer,
      (kept 21 (by decide)).trans context.dst, (kept 23 (by decide)).trans context.chunk,
      (kept 25 (by decide)).trans context.leaf, (kept 26 (by decide)).trans context.base,
      (kept 27 (by decide)).trans context.limit⟩
  refine ⟨_, ran, rfl, ⟨rfl, addr, rfl, rfl, addr, next⟩, (kept 2 (by decide)).trans top,
    result, ?_, mid, witness, above⟩
  rw [LaneResume.recover rep] at source
  rw [LaneResume.recover result]
  exact source

end LeanKey.Machine.LeafChains

#print axioms LeanKey.Machine.LeafChains.live
#print axioms LeanKey.Machine.LeafChains.enter
