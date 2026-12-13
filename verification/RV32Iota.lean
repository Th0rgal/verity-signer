import verification.RV32IotaDispatch
import verification.RV32IotaStores
import verification.RV32ChiSweep

set_option autoImplicit false

namespace LeanKey.Machine.Iota

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast RoundsStack IotaValue

def updateLane (buf : Buf) (round : Round) :=
  st buf 0 (ld buf 0 (by decide) ^^^ rcF round.val.toUInt32) (by decide)

def Exit (top : UInt32) (round : Round) (buf : Buf) (final : Machine) :=
  final.cpu.pc = (if round.val.toUInt32 + 1 = 24 then 0x6006258a else 0x6006258e) ∧
  final.cpu.regs 2 = top ∧ final.cpu.regs 24 = Wipe.base ∧ final.cpu.regs 8 = 1 ∧
  final.cpu.regs 19 = round.val.toUInt32 + 1 ∧ Frame.Represents final.data (updateLane buf round)

theorem refines {fetch rom : Fetch} (code : IotaDispatch.Code fetch rom) (stores : IotaStores.Code fetch)
    {allowed : Writable} (safe : IotaTable.Protected allowed) (permits : Wipe.Permits allowed)
    {regs : Frame.Regs} (stack : Stack allowed regs) {mid : Machine} {buf : Buf} (round : Round)
    (ready : ChiSave.Exit (sp regs) buf mid) (words : ChiSpills.Saved (sp regs) mid.data buf)
    (slots : IotaDispatch.Slots (sp regs) round mid.data) :
    ∃ steps final, mappedRun fetch rom allowed steps mid = some final ∧ Exit (sp regs) round buf final ∧
      ∀ slot : UInt32, slot.toNat ≤ 428 → RV32Word.load final.data (sp regs + slot) =
        RV32Word.load mid.data (sp regs + slot) := by
  obtain ⟨pc, top, base, _, rep⟩ := ready
  obtain ⟨cost, live, ran, loaded⟩ := IotaDispatch.run code safe stack mid.cpu.regs mid.data round top base slots
  obtain ⟨spEq, baseEq, current, hi, lo, lowWord, highWord, cross, hi8, hi16⟩ := loaded
  rw [← pc] at ran
  have store := IotaStores.run stores code.runtime permits live mid.data baseEq
  rw [current, lowWord, highWord, cross, hi8, hi16, lo, hi] at store
  obtain ⟨same, addr, tag, count⟩ := IotaStores.preserved live
  refine ⟨_, _, (mapped_append ran 82).trans (lift_mapped store rom),
    ⟨rfl, same.trans spEq, addr.trans baseEq, tag, count.trans (by rw [current]),
      IotaValue.refines rep words round⟩, ?_⟩
  intro slot fits
  simp (disch := first | exact fits | decide) only [saved, ChiWrite.loadPut stack]

end LeanKey.Machine.Iota

#print axioms LeanKey.Machine.Iota.refines
