import verification.RV32Permutation
import verification.RV32SqueezeSetup

set_option autoImplicit false

namespace LeanKey.Machine.SqueezeEntry

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def sp (regs : Frame.Regs) := LaneDispatch.sp regs + 176

structure Stack (allowed : Writable) (regs : Frame.Regs) : Prop where
  prior : RoundsStack.Stack allowed regs
  words : ∀ index : Fin 4, wordAllowed allowed (sp regs + UInt32.ofNat (12 + 4 * index.val)) = true
  apart : ∀ off : UInt32, 12 ≤ off → off < 28 → Wipe.limit ≤ sp regs + off

theorem stack_witness (regs : Frame.Regs) (top : regs 2 = 0x611ffff0) :
    Stack Frame.sampleRam regs := by
  have position : sp regs = 0x611fff70 := by
    simp [sp, LaneDispatch.sp, XorFrame.sp, FirstLane.caller, SpongeFrame.pushed,
      SpongeFrame.sp, Address.caller, KeygenFrame.pushed, KeygenFrame.sp,
      FinishFrame.pushed, FinishFrame.sp, top]
  refine ⟨RoundsStack.stack_witness regs top, ?_, ?_⟩
  · rw [position]; decide +kernel
  · intro off _ small
    rw [position, UInt32.le_iff_toNat_le, UInt32.toNat_add]
    change off.toNat < 28 at small
    change 1627455488 ≤ (1629486960 + off.toNat) % 4294967296
    omega

theorem unchanged {allowed : Writable} {regs : Frame.Regs} (stack : Stack allowed regs)
    (data : RV32Memory.Bytes) (value : UInt32) {slot addr : UInt32}
    (lo : 12 ≤ slot) (hi : slot ≤ 24) (below : addr < Wipe.limit) :
    RV32Word.store data (sp regs + slot) value addr = data addr := by
  have different (index : UInt32) (small : index < 4) : addr ≠ sp regs + slot + index := by
    have fits : 12 ≤ slot + index ∧ slot + index < 28 := by
      change 12 ≤ slot.toNat at lo
      change slot.toNat ≤ 24 at hi
      change index.toNat < 4 at small
      change 12 ≤ (slot + index).toNat ∧ (slot + index).toNat < 28
      rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
      exact ⟨Nat.le_trans lo (Nat.le_add_right ..), Nat.add_lt_add_of_le_of_lt hi small⟩
    rw [UInt32.add_assoc]
    exact UInt32.ne_of_lt (UInt32.lt_of_lt_of_le below (stack.apart _ fits.1 fits.2))
  apply RV32Word.store_other
  · simpa only [UInt32.add_zero] using different 0 (by decide)
  all_goals exact different _ (by decide)

def Ready (regs : Frame.Regs) (input : Buf) (final : Machine) :=
  final.cpu.pc = 0x6006583e ∧ final.cpu.regs 2 = sp regs ∧
  Frame.Represents final.data (permute (xorLanes KeygenSponge.src 31 true 0 (LaneDispatch.state input) 0)) ∧
  LaneResume.afterPermute (LaneResume.snapshot final.data) = keygenF input ∧
  ∃ prior, Permutation.Linked regs input prior ∧ final.cpu.regs = SqueezeSetup.registers prior.cpu.regs ∧
    final.data = SqueezeSetup.saved prior.data (sp regs)

theorem advance {fetch : Fetch} (code : SqueezeSetup.Code fetch) {allowed : Writable}
    {regs : Frame.Regs} (stack : Stack allowed regs) {input : Buf} {mid : Machine}
    (linked : Permutation.Linked regs input mid) :
    ∃ final, RV32Memory.run fetch allowed 20 mid = some final ∧ Ready regs input final := by
  obtain ⟨offset, size⟩ := Permutation.squeezeArgs linked
  have witness := linked
  obtain ⟨pc, top, base, keygen, caller, _, _, _, _, _, rep⟩ := linked
  change mid.cpu.regs 2 = sp regs at top
  have access : SqueezeSetup.Access allowed (mid.cpu.regs 2) := by
    rw [top]; exact ⟨stack.words 2, stack.words 0, stack.words 1⟩
  have ran := SqueezeSetup.run code allowed mid.cpu.regs mid.data offset size base access
  rw [← pc, top] at ran
  have intact : Frame.Represents (SqueezeSetup.saved mid.data (sp regs))
      (permute (xorLanes KeygenSponge.src 31 true 0 (LaneDispatch.state input) 0)) := by
    intro pos fits
    have below := Frame.arena_bound pos fits
    simp (disch := decide) only [SqueezeSetup.saved, unchanged stack _ _ _ _ below, rep pos fits]
  refine ⟨_, ran, rfl, top, intact, ?_, mid, witness, rfl, rfl⟩
  rw [LaneResume.recover rep] at keygen
  exact (congrArg LaneResume.afterPermute (LaneResume.recover intact)).trans keygen

end LeanKey.Machine.SqueezeEntry

#print axioms LeanKey.Machine.SqueezeEntry.stack_witness
#print axioms LeanKey.Machine.SqueezeEntry.unchanged
#print axioms LeanKey.Machine.SqueezeEntry.advance
