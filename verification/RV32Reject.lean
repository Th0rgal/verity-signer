import verification.RV32Clear
import verification.RV32FinishReturn
import verification.RV32RejectEdges

set_option autoImplicit false

namespace LeanKey.Machine.Reject

open LeanNative LeanNative.RV32Leaf
open LeanNative.RV32Memory (Writable)

structure Layout (fetch : Fetch) : Prop where
  edges : Edges fetch
  common : Clear.Region fetch 0x60073f4c
  stale : Clear.Region fetch 0x60073fae
  jump : fetchInst fetch 0x60073fd8 = some (.jump 0xffffff9e)
  restore : Loaded fetch 0x60073f94 FinishFrame.restore

def Exit (pc : UInt32) : Prop := pc = 0x60073f26 ∨ pc = 0x60073f40 ∨ pc = 0x60073fa2

private theorem jump_back {fetch : Fetch} {pc offset target : UInt32}
    (decoded : fetchInst fetch pc = some (.jump offset)) (address : pc + offset = target)
    (last : Frame.Regs) : run fetch 1 ⟨pc, last⟩ = some ⟨target, last⟩ := by
  rw [run_next (inst := .jump offset) (by exact decoded)]
  simp [run, execute, address]

theorem clear {fetch : Fetch} (layout : Layout fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (permits : Wipe.Permits allowed) (pc : UInt32) (exit : Exit pc)
    (regs : Frame.Regs) (data : RV32Memory.Bytes) (ptr : regs 8 = Wipe.base) :
    ∃ steps last, RV32Memory.run fetch allowed steps ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨0x60073f76, last⟩, Wipe.cleared data⟩ ∧ Preserved regs last := by
  have common (count : Nat) (next : Frame.Regs)
      (began : RV32Memory.run fetch allowed count ⟨⟨pc, regs⟩, data⟩ = some ⟨⟨0x60073f4c, next⟩, data⟩)
      (kept : Preserved regs next) :
      ∃ last, RV32Memory.run fetch allowed (count + 720891) ⟨⟨pc, regs⟩, data⟩ =
        some ⟨⟨0x60073f76, last⟩, Wipe.cleared data⟩ ∧ Preserved regs last := by
    obtain ⟨last, ran, stable⟩ := Clear.run runtime layout.common allowed permits next data
    simp only [UInt32.reduceAdd] at ran
    exact ⟨last, (RV32Memory.run_append began 720891).trans ran, kept.trans stable⟩
  rcases exit with rfl | rfl | rfl
  · obtain ⟨next, began, kept⟩ := scalar_memory layout.edges runtime regs ptr allowed data
    exact ⟨_, common 11 next began kept⟩
  · obtain ⟨next, began, kept⟩ := message_memory layout.edges runtime regs allowed data
    exact ⟨_, common 8 next began kept⟩
  · obtain ⟨next, began, kept⟩ := ticket_memory layout.edges runtime regs allowed data
    obtain ⟨last, ran, stable⟩ := Clear.run runtime layout.stale allowed permits next data
    simp only [UInt32.reduceAdd] at ran
    have jump := jump_back (target := 0x60073f76) layout.jump (by decide +kernel) last
    exact ⟨8 + (720891 + 1), last, (RV32Memory.run_append began (720891 + 1)).trans
      ((RV32Memory.run_append ran 1).trans (RV32Memory.lift_run jump allowed _)), kept.trans stable⟩

theorem wipe {fetch : Fetch} (layout : Layout fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (permits : Wipe.Permits allowed) (pc : UInt32) (exit : Exit pc)
    (regs : Frame.Regs) (data : RV32Memory.Bytes) (ptr : regs 8 = Wipe.base) :
    ∃ steps last, RV32Memory.run fetch allowed steps ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨0x60073f94, last⟩, Wipe.refused data⟩ ∧ last 10 = Wipe.base ∧ Preserved regs last := by
  obtain ⟨count, next, ran, kept⟩ := clear layout runtime allowed permits pc exit regs data ptr
  obtain ⟨last, done, result, stable⟩ := suffix layout.edges runtime allowed permits next (Wipe.cleared data)
  exact ⟨count + 13, last, (RV32Memory.run_append ran 13).trans done, result, kept.trans stable⟩

end LeanKey.Machine.Reject

#print axioms LeanKey.Machine.Reject.clear
#print axioms LeanKey.Machine.Reject.wipe
