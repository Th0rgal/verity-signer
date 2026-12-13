import verification.RV32ChiHeadValue
import verification.RV32ChiValue
import verification.RV32PiSweep

set_option autoImplicit false

namespace LeanKey.Machine.ChiStart

open LeanNative LeanNative.RV32Leaf LeanKey.Fast RoundsStack LaneXor

def value (buf : Buf) := ld buf 25 (by decide) ^^^
  ((~~~ ld buf 26 (by decide)) &&& ld buf 27 (by decide))

theorem computed {data : RV32Memory.Bytes} {buf : Buf} (rep : Frame.Represents data buf) :
    pair (ChiHeadValue.mixed (ThetaParity.bytes data) 200)
      (ChiHeadValue.mixed (ThetaParity.bytes data) 204) = value buf := by
  unfold ChiHeadValue.mixed value
  rw [ChiValue.chi, ← ChiValue.load rep 25 (by decide), ← ChiValue.load rep 26 (by decide),
    ← ChiValue.load rep 27 (by decide)]
  rfl

def Ready (top : UInt32) (buf : Buf) (final : RV32Memory.Machine) :=
  final.cpu.pc = 0x60063b3e ∧ final.cpu.regs 2 = top ∧ final.cpu.regs 24 = Wipe.base ∧
    final.cpu.regs 19 = Wipe.base + 215 ∧ pair (final.cpu.regs 8) (final.cpu.regs 9) = value buf ∧
    RoundState.Pointers top final.data ∧ Frame.Represents final.data buf

set_option maxRecDepth 4096 in
theorem advance {fetch : Fetch} (code : ChiHead.Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) {regs : Frame.Regs} (stack : Stack allowed regs)
    {buf : Buf} {mid : RV32Memory.Machine} (ready : PiSweep.Exit (sp regs) buf mid) :
    ∃ final, RV32Memory.run fetch allowed 272 mid = some final ∧ Ready (sp regs) buf final ∧
      final.data = mid.data := by
  obtain ⟨pc, ⟨top, _, _, _, base, _⟩, slots, rep⟩ := ready
  have ptr : RV32Word.load mid.data (mid.cpu.regs 2 + 376) = Wipe.base := by
    rw [top]; exact slots.2.2.2
  have ran := ChiHead.run code runtime permits mid.cpu.regs mid.data base ptr
    (by rw [top]; exact stack.words 94)
  rw [← pc] at ran
  obtain ⟨kept, arena, addr, low, high⟩ := ChiHeadValue.compute mid.cpu.regs mid.data base ptr
  exact ⟨_, ran, ⟨rfl, kept.trans top, arena, addr, (congrArg₂ pair low high).trans (computed rep),
    slots, rep⟩, rfl⟩

end LeanKey.Machine.ChiStart

#print axioms LeanKey.Machine.ChiStart.computed
#print axioms LeanKey.Machine.ChiStart.advance
