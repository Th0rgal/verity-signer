import verification.RV32ParentLoop
import verification.RV32LevelsInvoke
import verification.RV32ParentSetup
import verification.RV32LevelsSetup
import verification.RV32LevelsBack
import verification.RV32LevelsFinish

set_option autoImplicit false

namespace LeanKey.Machine.LevelSlots

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast LevelRange LevelsEntry

structure Saved (caller : Frame.Regs) (data : RV32Memory.Bytes) : Prop where
  position : SpongeFrame.sp caller = top
  intact : LevelsFrame.Intact caller data
  tree : RV32Word.load data (top + 16) = 0
  layer : RV32Word.load data (top + 12) = 2
  height : RV32Word.load data (top + 8) = 10

theorem above {before after : RV32Memory.Bytes} (high : ParentBody.Above before after) :
    KeygenKeep.Above before after := fun addr bound => high addr (UInt32.le_trans (by decide) bound)

theorem aboveStore (data : RV32Memory.Bytes) (value off : UInt32) (slot : off = 20 ∨ off = 24) :
    KeygenKeep.Above data (RV32Word.store data (top + off) value) := by
  intro addr high
  rcases slot with rfl | rfl <;> apply RV32Word.store_other
  all_goals exact Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le (by decide) high))

theorem word {before after : RV32Memory.Bytes} (high : ParentBody.Above before after)
    (addr : UInt32) (bounds : top ≤ addr ∧ top ≤ addr+1 ∧ top ≤ addr+2 ∧ top ≤ addr+3) :
    RV32Word.load after addr = RV32Word.load before addr :=
  RV32Word.load_congr (high _ bounds.1) (high _ bounds.2.1) (high _ bounds.2.2.1) (high _ bounds.2.2.2)

theorem Saved.keep {caller : Frame.Regs} {before after : RV32Memory.Bytes} (saved : Saved caller before)
    (high : ParentBody.Above before after) : Saved caller after := by
  obtain ⟨pos, intact, tree, layer, height⟩ := saved
  refine ⟨pos, ?_, ?_, ?_, ?_⟩
  · unfold LevelsFrame.Intact SpongeFrame.Intact at intact ⊢
    rw [pos] at intact ⊢
    simpa (disch := decide +kernel) only [word high] using intact
  all_goals rw [word high _ (by decide)]; assumption

theorem Saved.store {caller : Frame.Regs} {data : RV32Memory.Bytes} (saved : Saved caller data)
    (value off : UInt32) (slot : off = 20 ∨ off = 24) :
    Saved caller (RV32Word.store data (top + off) value) := by
  obtain ⟨pos, intact, tree, layer, height⟩ := saved
  unfold LevelsFrame.Intact SpongeFrame.Intact at intact
  rw [pos] at intact
  refine ⟨pos, ?_, ?_, ?_, ?_⟩
  · unfold LevelsFrame.Intact SpongeFrame.Intact
    rw [pos]
    rcases slot with rfl | rfl <;> simpa (disch := decide +kernel) only [XorFrame.load_other] using intact
  all_goals rcases slot with rfl | rfl <;> rw [XorFrame.load_other _ _ _ _ _ (by decide +kernel)] <;> assumption

theorem spill {data : RV32Memory.Bytes} {buf : Buf} (rep : Frame.Represents data buf) (value : UInt32) :
    Frame.Represents (RV32Word.store data (top + 20) value) buf := by
  intro pos fits
  have lt := Frame.arena_bound pos fits
  rw [RV32Word.store_other, rep pos fits]
  all_goals exact UInt32.ne_of_lt (UInt32.lt_of_lt_of_le lt (by decide))

structure Live (level : Fin 11) (regs : Frame.Regs) : Prop where
  stack : regs 2 = top
  arena : regs 8 = Wipe.base
  ptr : regs 9 = Wipe.base
  index : regs 16 = level.val.toUInt32
  guard : regs 19 = 0xffff01a1
  size : regs 22 = width level
  root : regs 23 = base level
  bias : regs 25 = 0xffff0011
  flag : regs 26 = 1
  limit : regs 27 = 65500

theorem setup {level : Fin 11} {regs last : Frame.Regs} {data : RV32Memory.Bytes}
    (live : Live level regs) (abi : Frame.ABI (LevelsAddressCall.registers regs data) last) :
    last 2 = top ∧ last 22 = width level ∧ ParentSetup.registers last 8 = Wipe.base ∧
    ParentBody.Live level 0 (ParentSetup.registers last) := by
  obtain ⟨_, _, ptr, kept⟩ := abi
  have stack := (kept 2 (by decide)).trans live.stack
  have size := (kept 22 (by decide)).trans live.size
  have root := (kept 23 (by decide)).trans live.root
  have arena := ptr.trans live.ptr
  refine ⟨stack, size, arena, stack, arena, rfl, (kept 19 (by decide)).trans live.guard,
    ?_, ?_, congrArg (· >>> (1 : UInt32)) size, root, ?_, (kept 25 (by decide)).trans live.bias,
    (kept 26 (by decide)).trans live.flag, (kept 27 (by decide)).trans live.limit⟩
  all_goals simp [ParentSetup.registers, arena, root, size, src, dst, count, UInt32.mul_comm, UInt32.add_comm]

end LeanKey.Machine.LevelSlots

#print axioms LeanKey.Machine.LevelSlots.Saved.keep
#print axioms LeanKey.Machine.LevelSlots.Saved.store
#print axioms LeanKey.Machine.LevelSlots.spill
#print axioms LeanKey.Machine.LevelSlots.setup
