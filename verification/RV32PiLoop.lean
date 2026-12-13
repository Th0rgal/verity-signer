import verification.RV32PiPointer
import verification.RV32PiBound
import verification.RV32RhoBase

set_option autoImplicit false

namespace LeanKey.Machine.PiLoop

open LeanNative LeanNative.RV32Leaf LeanKey.Fast RoundsStack RhoPointers

def Slots (top : UInt32) (data : RV32Memory.Bytes) :=
  RV32Word.load data (top + 20) = 0x60074354 ∧ RV32Word.load data (top + 24) = 8167 ∧
  RV32Word.load data (top + 372) = 0xcccccccd ∧ RV32Word.load data (top + 376) = Wipe.base

def Counters (top i : UInt32) (live : Frame.Regs) :=
  live 2 = top ∧ live 18 = i ∧ live 21 = 8 * (i - 1) ∧ live 23 = i + 1 ∧
  live 24 = Wipe.base ∧ live 25 = i + 4 ∧ live 26 = 2 * i

def Entry (top : UInt32) (index : Lane) (buf : Buf) (state : RV32Memory.Machine) :=
  state.cpu.pc = 0x60062f34 ∧ Counters top (lane index) state.cpu.regs ∧
    Slots top state.data ∧ Frame.Represents state.data buf

theorem initial {allowed : RV32Memory.Writable} {regs : Frame.Regs} (stack : Stack allowed regs)
    {input : Buf} {mid : RV32Memory.Machine} (ready : ThetaWrite.Ready regs input mid) :
    Slots (sp regs) mid.data := by
  have magic := RhoEntry.multiplier stack ready
  obtain ⟨_, _, _, _, _, _, prior, computed, writes, _⟩ := ready
  have kept (pos : UInt32) (fits : pos.toNat ≤ 428) :
      RV32Word.load mid.data (sp regs + pos) = RV32Word.load prior.data (sp regs + pos) := by
    rw [writes]
    apply RV32Word.load_congr <;> apply RhoEntry.outside
    all_goals try rw [UInt32.add_assoc]
    all_goals apply stack.apart
    all_goals simp only [UInt32.lt_iff_toNat_lt, UInt32.toNat_add, UInt32.reduceToNat]
    all_goals omega
  refine ⟨(kept 20 (by decide)).trans (RhoBase.parity computed),
    (kept 24 (by decide)).trans (PiBound.parity computed), magic, ?_⟩
  obtain ⟨_, _, _, _, _, _, entry, entered, same, _⟩ := computed
  rw [kept 376 (by decide), same]
  exact entered.2.2.1

theorem enterData {fetch : Fetch} (code : RhoStart.InitCode fetch) {allowed : RV32Memory.Writable}
    {regs : Frame.Regs} (stack : Stack allowed regs) {input : Buf} {mid : RV32Memory.Machine}
    (ready : ThetaWrite.Ready regs input mid) :
    ∃ final, RV32Memory.run fetch allowed 5 mid = some final ∧ final.data = mid.data ∧
      Entry (sp regs) 0 (ThetaWrite.written (RoundsStart.absorbed input)) final := by
  have slots := initial stack ready
  obtain ⟨pc, top, base, zero, rep, _⟩ := ready
  have ran := RhoStart.init code allowed mid.cpu.regs mid.data
  rw [← pc] at ran
  exact ⟨_, ran, rfl, rfl, ⟨top, rfl, zero, rfl, base, rfl, rfl⟩, slots, rep⟩

theorem enter {fetch : Fetch} (code : RhoStart.InitCode fetch) {allowed : RV32Memory.Writable}
    {regs : Frame.Regs} (stack : Stack allowed regs) {input : Buf} {mid : RV32Memory.Machine}
    (ready : ThetaWrite.Ready regs input mid) :
    ∃ final, RV32Memory.run fetch allowed 5 mid = some final ∧
      Entry (sp regs) 0 (ThetaWrite.written (RoundsStart.absorbed input)) final := by
  obtain ⟨final, ran, _, result⟩ := enterData code stack ready
  exact ⟨final, ran, result⟩

end LeanKey.Machine.PiLoop

#print axioms LeanKey.Machine.PiLoop.initial
#print axioms LeanKey.Machine.PiLoop.enter

#print axioms LeanKey.Machine.PiLoop.enterData
