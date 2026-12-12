import verification.RV32SealBody
import verification.RV32SealFrame
import verification.RV32Complete

set_option autoImplicit false

namespace LeanKey.Machine.Seal

open LeanNative LeanNative.RV32Leaf LeanKey.Fast SealRange SealBody
open _root_.Spec.Fast

structure Layout (fetch : Fetch) : Prop where
  header : Loaded fetch SealCall.target SealFrame.header
  body : SealBody.Layout fetch
  footer : Loaded fetch 0x60066078 SealFrame.footer

theorem outside (data : RV32Memory.Bytes) (pos : UInt32) (above : Wipe.limit ≤ pos) :
    scrub data pos = data pos := by
  rw [UInt32.le_iff_toNat_le] at above
  change 1627455488 ≤ pos.toNat at above
  rw [scrub, erase, ite_eq_right (fun h => Nat.not_lt_of_ge above h.2), erase,
    ite_eq_right (fun h => Nat.not_lt_of_ge (Nat.le_trans (by decide) above) h.2)]

theorem represents (data : RV32Memory.Bytes) (input : Buf) (rep : Frame.Represents data input) :
    Frame.Represents (scrub data) (sealReply input) := by
  intro pos inside
  have flagEq : flag data = at_ input 646 := rep 646 (by decide)
  have absolutePos : (Wipe.base + UInt32.ofNat pos).toNat = 1627389952 + pos :=
    absolute pos (Nat.le_of_lt inside)
  rw [sealReply_at input pos inside, scrub, erase, erase, absolutePos, rep pos inside,
    start, SealMiddle.start, flagEq]
  change pos < 65536 at inside
  have upper : 1627389952 + pos < 1627389952 + 65536 := Nat.add_lt_add_left inside _
  simp only [upper, and_true, Nat.add_le_add_iff_left, Nat.add_lt_add_iff_left, Nat.zero_le, true_and]
  by_cases clean : at_ input 646 = 0
  · simp only [clean, ↓reduceIte, true_and]
    change (if 28646 ≤ pos then 0 else if pos < 23000 then 0 else at_ input pos) = _
    by_cases low : pos < 23000
    · simp [low, Nat.not_le_of_lt low]
    · by_cases high : pos < 28646
      · simp [low, Nat.le_of_not_lt low, high, Nat.not_le_of_lt high]
      · simp [high, Nat.le_of_not_lt high]
  · simp only [clean, ↓reduceIte, false_and]
    change (if 23000 ≤ pos then 0 else if pos < 23000 then 0 else at_ input pos) = 0
    split <;> first | rfl | exact ite_eq_left (Nat.lt_of_not_ge (by assumption))

theorem refines {fetch : Fetch} (code : Layout fetch) (allowed : RV32Memory.Writable)
    (permits : Wipe.Permits allowed) (regs : Frame.Regs) (data : RV32Memory.Bytes)
    (access : SealFrame.Accessible allowed regs) (apart : SealFrame.Separate regs)
    (input : Buf) (rep : Frame.Represents data input) (ptr : regs 10 = Wipe.base) :
    let memory := SealFrame.saved regs data
    ∃ final, RV32Memory.run fetch allowed (7 + cost memory + 10) ⟨⟨SealCall.target, regs⟩, data⟩ =
      some ⟨⟨regs 1 &&& 0xfffffffe, final⟩, scrub memory⟩ ∧ final 10 = Wipe.base ∧
      Frame.ABI regs final ∧ Frame.Represents (scrub memory) (sealReply input) := by
  intro memory
  have pushed := SealFrame.enter code.header regs data allowed access
  have intact : Frame.Represents memory input := by
    intro pos inside
    exact (SealFrame.saved_below regs data apart _ (Frame.arena_bound pos inside)).trans (rep pos inside)
  obtain ⟨last, ran, kept⟩ := SealBody.run code.body allowed permits (SealFrame.pushed regs) memory ptr
  have slots := (SealFrame.saved_intact regs data).of_agree_above apart (outside memory)
  have pop := SealFrame.pop code.footer regs last (scrub memory) allowed access slots (kept 2 (.inl rfl))
  have first := (RV32Memory.run_append pushed (cost memory)).trans ran
  have live : ∀ reg : Reg, reg = 3 ∨ reg = 4 ∨ 21 ≤ reg ∧ reg ≤ 27 → last reg = regs reg := by
    intro reg member
    have other : reg ≠ 2 := by intro same; subst reg; revert member; decide
    exact (kept reg (.inr member)).trans (by simp [SealFrame.pushed, FinishFrame.pushed, other])
  obtain ⟨link, old0, old1, result, stable⟩ := SealFrame.restored_abi regs last live
  exact ⟨_, (RV32Memory.run_append first 10).trans pop, result, ⟨link, old0, old1, stable⟩,
    represents memory input intact⟩

theorem boundary_mutant :
    let data : RV32Memory.Bytes := fun pos => if pos = Wipe.base + 646 then 0 else 0xa5
    scrub data (addr 22999) = 0 ∧ scrub data (addr 23000) = 0xa5 ∧
    scrub data (addr 28645) = 0xa5 ∧ scrub data (addr 28646) = 0 ∧
    scrub data (addr 28646) ≠ erase data 28647 65536 (addr 28646) ∧
    scrub (fun _ => 0xa5) (addr 23000) = 0 := by decide +kernel

end LeanKey.Machine.Seal

#print axioms LeanKey.Machine.Seal.refines
#print axioms LeanKey.Machine.Seal.boundary_mutant
