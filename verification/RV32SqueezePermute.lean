import verification.RV32Permutation
import LeanNative.Semantics.RV32MemoryLocality

set_option autoImplicit false

namespace LeanKey.Machine.SqueezePermute

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast RoundsStack

theorem run {fetch rom : Fetch} (push : RoundsFrame.Code fetch) (setup : RoundsSetup.Code fetch)
    (code : Permutation.Code fetch rom) (pop : RoundsReturn.Code fetch) {narrow : Writable}
    (safe : RhoTable.Protected narrow) (constants : IotaTable.Protected narrow)
    (permits : Wipe.Permits narrow) {regs : Frame.Regs} (stack : Stack narrow regs)
    (caller : Frame.Regs) (data : RV32Memory.Bytes) (buf : Buf)
    (base : caller 10 = Wipe.base) (zero : caller 11 = 0) (rep : Frame.Represents data buf)
    (top : caller 2 = LaneDispatch.sp regs + 176) (outside : ∀ addr, caller 2 ≤ addr → narrow addr = false) :
    ∃ steps final, mappedRun fetch rom narrow steps ⟨⟨0x6006244e, caller⟩, data⟩ = some final ∧
      Permutation.Returned caller buf final ∧ ∀ addr, caller 2 ≤ addr → final.data addr = data addr := by
  have frame := stack.prior.prior.prior.prior.prior.prior.first.inner
  have same : XorFrame.sp caller = LaneDispatch.sp regs := by
    rw [XorFrame.sp, top, UInt32.add_assoc, show (176 : UInt32) + 0xffffff50 = 0 from rfl, UInt32.add_zero]
  have access : XorFrame.Accessible narrow caller := by
    unfold XorFrame.Accessible
    rw [same]
    exact frame.1
  have apart : XorFrame.Separate caller := by
    intro offset _ small
    rw [same]
    exact frame.2.2.2.2.2 offset small
  have pushed := RoundsFrame.run push caller data access zero
  have represented : Frame.Represents (XorFrame.saved caller data) buf := by
    intro pos fits
    rw [XorFrame.saved_below _ _ apart _ (Frame.arena_bound pos fits), rep pos fits]
  have position : sp regs = caller 2 - 432 := by rw [top]; rfl
  have saves := RoundsSaves.ofIntact (XorFrame.saved_intact caller data)
  rw [← position] at saves
  let mid : Machine := ⟨⟨0x6006248e, fun r => if r = 12 then 23 else RoundsFrame.pushed caller r⟩,
    XorFrame.saved caller data⟩
  have midSp : mid.cpu.regs 2 = sp regs := by
    change caller 2 + 0xfffffe50 = _
    rw [position, UInt32.sub_eq_add_neg]; rfl
  obtain ⟨steps, final, body, returned⟩ := Permutation.call setup code pop safe constants permits stack
    (mid := mid) rfl midSp base zero represented saves position
  have ran := (mapped_append (lift_mapped pushed rom) steps).trans body
  exact ⟨_, final, ran, returned, fun addr ge => mappedRun_frame ran addr (outside addr ge)⟩

end LeanKey.Machine.SqueezePermute

#print axioms LeanKey.Machine.SqueezePermute.run
