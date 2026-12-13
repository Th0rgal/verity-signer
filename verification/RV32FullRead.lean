import verification.RV32FullEntry
import verification.RV32LoopRead

set_option autoImplicit false

namespace LeanKey.Machine.FullRead

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast FullEntry

def result (block : Phase) (lane : UInt32) (buf : Buf) (mid : Machine) : Machine :=
  let regs := LoopReadRegs.before lane buf mid
  let data := LoopReadSlots.before top lane buf mid
  ⟨⟨if block.flag = 0 then 0x60064ad4 else 0x600649e8, LoopReadGate.registers regs data⟩,
    RV32Word.store data (top + 116) (FullEntry.position block lane)⟩

theorem access : LoopSweep.Access LeafSeed.inner top := by
  have valid : ∀ idx : Fin 8, (LoopByte.site idx).slot.all
      (fun slot => wordAllowed LeafSeed.inner (top + slot)) = true := by decide +kernel
  intro idx slot member
  specialize valid idx
  rw [show (LoopByte.site idx).slot = some slot from member] at valid
  exact valid

theorem flag {block : Phase} {lane : UInt32} {buf : Buf} {mid : Machine} (ready : Ready block lane buf mid) :
    RV32Word.load (LoopReadSlots.before top lane buf mid) (top + 52) = block.flag := by
  simp (disch := decide +kernel) only [LoopReadSlots.before_eq, LoopReadStart.saved, ready.stack,
    XorFrame.load_other, ready.flag]

theorem run {fetch : Fetch} (header : LoopReadStart.Code fetch) (loads : LoopByte.Layout fetch)
    (gate : LoopReadGate.Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {block : Phase} {lane : UInt32} (active : lane < 17) {buf : Buf} {mid : Machine}
    (ready : Ready block lane buf mid) :
    let final := result block lane buf mid
    RV32Memory.run fetch LeafSeed.inner 88 mid = some final ∧ Frame.Represents final.data buf := by
  have allowed : LoopReadStart.Access LeafSeed.inner top := by unfold LoopReadStart.Access; decide +kernel
  obtain ⟨start, rep, stack, _, addr⟩ := LoopWindow.openWindow header runtime allowed apart
    ready.pc ready.rep ready.stack ready.ptr ready.start
  obtain ⟨sweep, stackEq, _, represented⟩ := LoopSweep.sweep loads runtime LeafSeed.region.1
    access apart active ⟨stack, addr, rep⟩
  let before := LoopReadRegs.before lane buf mid
  let data := LoopReadSlots.before top lane buf mid
  change before 2 = top at stackEq
  have prior : before 25 = FullEntry.position block lane := ready.pos
  have branch := LoopReadGate.run gate LeafSeed.inner before data
    (by rw [stackEq]; unfold LoopReadGate.Access; decide +kernel)
  have mode : RV32Word.load data (top + 52) = block.flag := flag ready
  rw [stackEq, mode, LoopReadGate.saved, stackEq, prior] at branch
  have through := (RV32Memory.run_append start 69).trans sweep
  refine ⟨(RV32Memory.run_append through 5).trans branch, ?_⟩
  intro pos fits
  change RV32Word.store data (top + 116) (FullEntry.position block lane) (Wipe.base + UInt32.ofNat pos) = _
  rw [LaneSweep.unchanged apart (by decide) (Frame.arena_bound pos fits)]
  exact represented pos fits

end LeanKey.Machine.FullRead

#print axioms LeanKey.Machine.FullRead.access
#print axioms LeanKey.Machine.FullRead.flag
#print axioms LeanKey.Machine.FullRead.run
