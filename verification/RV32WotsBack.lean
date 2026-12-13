import verification.RV32WotsBackHead
import verification.RV32WotsBackSlots
import verification.RV32WotsBackRegs

set_option autoImplicit false

namespace LeanKey.Machine.WotsBack

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

structure Code (fetch : Fetch) : Prop where
  head : WotsBackHead.Code fetch
  slots : ∀ idx, WotsBackSlots.Code fetch idx
  regs : ∀ idx, WotsBackRegs.Code fetch idx
  last : WotsBackRegs.LastCode fetch

def Ready (regs : Frame.Regs) (input : Buf) (origin : Machine) (final : Machine) :=
  final.cpu.pc = 0x600666f8 ∧ final.cpu.regs 2 = 0x611fff00 ∧ final.cpu.regs 18 = Wipe.base ∧
  final.cpu.regs 19 = 1 ∧ final.cpu.regs 20 = 0 ∧ WotsSpills.Saved final.data 9 ∧
  Frame.Represents final.data (LaneResume.snapshot final.data) ∧
  wotsChains (LaneResume.snapshot final.data) false 1 = wotsChains input false 0 ∧
  ∃ prior, WotsEntry.Ready regs input origin prior ∧ ∀ addr, 0x611fff48 ≤ addr → final.data addr = prior.data addr

theorem advance {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {regs : Frame.Regs} {origin : Machine} {mid : Machine} {input : Buf} (returned : ChainResume.Returned regs input origin mid) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam 340 mid = some final ∧ Ready regs input origin final := by
  obtain ⟨first, ran, pc, top, base, index, last, pointers, saved, rep, source, prior, ready, high⟩ :=
    WotsBackHead.advance code.head runtime returned
  obtain ⟨live, data, buf, slots, kept, above, represented, remaining⟩ := WotsBackSlots.run code.slots runtime
    first.cpu.regs top base first.data saved _ rep
  rw [← pc] at slots
  have ptrs : WotsWindow.Pointers live 7 := by
    intro pos bound
    have safe : ∀ idx : Fin 7, WotsPointers.pointer idx ≠ 1 ∧ WotsPointers.pointer idx ≠ 8 ∧
        WotsPointers.pointer idx ≠ 10 ∧ WotsPointers.pointer idx ≠ 11 := by decide +kernel
    obtain ⟨link, temp, arg, arg'⟩ := safe pos
    exact (kept _ link temp arg arg').trans (pointers pos bound)
  obtain ⟨out, mem, finish, next, zero, arenaBase, sp, result, intact⟩ := WotsBackRegs.run code.regs code.last
    runtime live ptrs ((kept 18 (by decide) (by decide) (by decide) (by decide)).trans base)
    ((kept 20 (by decide) (by decide) (by decide) (by decide)).trans index)
    ((kept 23 (by decide) (by decide) (by decide) (by decide)).trans last) data buf represented
  have through := (RV32Memory.run_append ran 171).trans slots
  have same (addr : UInt32) (large : 0x611fff00 ≤ addr) : mem addr = first.data addr := by
    have outside := UInt32.le_trans (by decide : Wipe.limit ≤ 0x611fff00) large
    exact (intact addr outside).trans (above addr outside)
  refine ⟨_, (RV32Memory.run_append through 147).trans finish, rfl, ?_, arenaBase, next, zero,
    WotsBackHead.saved saved same, ?_, ?_, prior, ready, ?_⟩
  · exact sp.trans ((kept 2 (by decide) (by decide) (by decide) (by decide)).trans top)
  · rw [LaneResume.recover result]; exact result
  · rw [LaneResume.recover result, remaining]; exact source
  · intro addr large; exact (same addr (UInt32.le_trans (by decide) large)).trans (high addr large)

end LeanKey.Machine.WotsBack

#print axioms LeanKey.Machine.WotsBack.advance
