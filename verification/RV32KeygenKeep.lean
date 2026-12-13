import verification.RV32LeavesLoop
import verification.RV32LevelsFrame

set_option autoImplicit false

namespace LeanKey.Machine.KeygenKeep

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def top : UInt32 := 0x611fffc0

def Above (before after : RV32Memory.Bytes) := ∀ addr, top ≤ addr → after addr = before addr

theorem Above.trans {first mid last} (left : Above first mid) (right : Above mid last) : Above first last :=
  fun addr high => (right addr high).trans (left addr high)

theorem address {regs : Frame.Regs} (position : regs 2 = top) (data : RV32Memory.Bytes) :
    Above data (AddressFrame.saved regs data) := by
  intro addr high
  unfold AddressFrame.saved AddressFrame.sp
  rw [position]
  simp (disch := (exact Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le (by decide) high)))) only
    [top, UInt32.reduceAdd, RV32Word.store_other]

theorem sponge {regs : Frame.Regs} (position : regs 2 = top) (data : RV32Memory.Bytes) :
    Above data (SpongeClear.cleared regs data) := by
  intro addr high
  rw [SpongeClear.cleared, SealRange.erase, ite_eq_right (fun h =>
    UInt32.not_lt.mpr high (UInt32.lt_trans (show addr < 1627390152 from h.2) (by decide)))]
  unfold SpongeFrame.saved SpongeFrame.sp
  rw [position]
  simp (disch := (exact Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le (by decide) high)))) only
    [top, UInt32.reduceAdd, RV32Word.store_other]

theorem leaves {regs : Frame.Regs} (position : LeavesFrame.sp regs = 0x611fff80) (data : RV32Memory.Bytes) :
    Above data (RV32Word.store (LeavesFrame.saved regs data) (LeavesFrame.sp regs + 8) 0xffff0011) := by
  intro addr high
  unfold LeavesFrame.saved
  rw [position]
  simp (disch := (exact Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le (by decide) high)))) only
    [UInt32.reduceAdd, RV32Word.store_other]

theorem levels {regs : Frame.Regs} (position : SpongeFrame.sp regs = 0x611fff70) (data : RV32Memory.Bytes) :
    Above data (LevelsFrame.frame regs data) := by
  intro addr high
  unfold LevelsFrame.frame LevelsFrame.saved LevelsFrame.sp SpongeFrame.saved
  rw [position]
  simp (disch := (exact Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le (by decide) high)))) only
    [UInt32.reduceAdd, RV32Word.store_other]

def Stable (before after : Frame.Regs) := ∀ reg : Reg, 19 ≤ reg → reg ≤ 27 → after reg = before reg

theorem Stable.trans {first mid last} (left : Stable first mid) (right : Stable mid last) : Stable first last :=
  fun reg lo hi => (right reg lo hi).trans (left reg lo hi)

theorem stable {before after : Frame.Regs} (kept : Preserved before after) : Stable before after :=
  fun reg lo hi => kept reg (.inr (.inr (.inr ⟨Fin.le_trans (by decide : (18 : Reg) ≤ 19) lo, hi⟩)))

theorem restored {before after : Frame.Regs} (saved : SpongeReturn.Restored after before) : Stable before after := by
  obtain ⟨_, _, _, _, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩ := saved
  have cases : ∀ reg : Reg, 19 ≤ reg → reg ≤ 27 → reg = 19 ∨ reg = 20 ∨ reg = 21 ∨ reg = 22 ∨
      reg = 23 ∨ reg = 24 ∨ reg = 25 ∨ reg = 26 ∨ reg = 27 := by decide +kernel
  intro reg lo hi
  rcases cases reg lo hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

def Saved (regs : Frame.Regs) (data : RV32Memory.Bytes) (input : Buf) (after : Machine) :=
  ∃ middle, KeygenEntry regs data input middle ∧ Above (KeygenFrame.saved middle.cpu.regs middle.data) after.data ∧
    Stable middle.cpu.regs after.cpu.regs

theorem Saved.next {regs data input mid final} (saved : Saved regs data input mid)
    (same : Above mid.data final.data) (kept : Stable mid.cpu.regs final.cpu.regs) : Saved regs data input final := by
  obtain ⟨caller, entry, high, live⟩ := saved
  exact ⟨caller, entry, high.trans same, live.trans kept⟩

theorem first {regs : Frame.Regs} (layout : regs 2 = 0x611ffff0) {data : RV32Memory.Bytes} {input : Buf}
    {origin final : Machine} {middle : Machine} {before : Frame.Regs} {memory : RV32Memory.Bytes}
    (entered : AddressEntry regs data input middle) (kept : Preserved middle.cpu.regs before)
    (cleared : origin.data = SpongeClear.cleared before memory)
    (high : ∀ addr, Wipe.limit ≤ addr → memory addr = AddressFrame.saved middle.cpu.regs middle.data addr)
    (abi : SpongeReturn.Restored final.cpu.regs before)
    (same : ∀ addr, SpongeScope.inner addr = false → final.data addr = origin.data addr) :
    Saved regs data input final := by
  obtain ⟨_, _, sp, _, _, caller, start, written, live⟩ := entered
  have position : middle.cpu.regs 2 = top := by rw [sp, FinishFrame.sp, layout]; rfl
  have prior := (kept 2 (by decide)).trans position
  have initial : Stable caller.cpu.regs (KeygenFrame.pushed caller.cpu.regs) := by
    intro reg lo _
    exact KeygenFrame.pushed_other _ _ (by intro eq; subst reg; revert lo; decide)
  refine ⟨caller, start, ?_, initial.trans ((stable live).trans ((stable kept).trans (restored abi)))⟩
  intro addr above
  have outside : SpongeScope.inner addr = false := decide_eq_false (fun h =>
    UInt32.not_lt.mpr above (UInt32.lt_trans h.2 (by decide)))
  rw [same addr outside, cleared, sponge prior memory addr above, high addr (UInt32.le_trans (by decide) above),
    address position middle.data addr above, written]
  exact ite_eq_right (Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le (by decide : Wipe.base + 646 < top) above)))

end LeanKey.Machine.KeygenKeep

#print axioms LeanKey.Machine.KeygenKeep.first
#print axioms LeanKey.Machine.KeygenKeep.levels
#print axioms LeanKey.Machine.KeygenKeep.leaves
