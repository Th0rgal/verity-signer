import verification.RV32LoopWindow
import verification.RV32LoopByte

set_option autoImplicit false

namespace LeanKey.Machine.LoopSweep

open LeanNative LeanNative.RV32Leaf LeanKey.Fast LaneDispatch LoopByte LoopWindow

def indices : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]

def assign (source : UInt32 → UInt8) (regs : Frame.Regs) (index : Fin 8) : Frame.Regs :=
  let write := fun reg => if reg ≠ 0 ∧ reg = (site index).dst then
    (source (UInt32.ofNat index.val)).toUInt32 else regs reg
  if (site index).call then Wipe.called write (next index) else write

def spill (top : UInt32) (source : UInt32 → UInt8) (data : RV32Memory.Bytes) (index : Fin 8) :=
  match (site index).slot with
  | none => data
  | some slot => RV32Word.store data (top + slot) (source (UInt32.ofNat index.val)).toUInt32

def Ready (top lane : UInt32) (regs : Frame.Regs) (data : RV32Memory.Bytes) (input : Buf) :=
  regs 2 = top ∧ regs 19 = lastAddr lane ∧ Frame.Represents data input

def Access (allowed : RV32Memory.Writable) (top : UInt32) :=
  ∀ index : Fin 8, ∀ slot ∈ (site index).slot, RV32Memory.wordAllowed allowed (top + slot) = true

theorem access {allowed : RV32Memory.Writable} {regs : Frame.Regs}
    (stack : EightBytes.Stack allowed regs) : Access allowed (sp regs) := by
  obtain ⟨s0, s1, s2, s3, s4, _⟩ := WriteStep.access stack
  intro index slot member
  have cases : ∀ i : Fin 8, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by decide
  rcases cases index with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [site] at member <;> subst slot
  · exact s0
  · exact s1
  · exact s2
  · exact s3
  · exact s4

theorem one {fetch : Fetch} (layout : Layout fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : RV32Memory.Writable} (permits : Wipe.Permits allowed) {top lane : UInt32}
    (access : Access allowed top) (apart : LaneSweep.Apart top) (active : lane < 17)
    {regs : Frame.Regs} {data : RV32Memory.Bytes} {input : Buf} (ready : Ready top lane regs data input)
    (index : Fin 8) :
    let out := assign (bytes input lane) regs index
    let memory := spill top (bytes input lane) data index
    RV32Memory.run fetch allowed (cost index) ⟨⟨(site index).pc, regs⟩, data⟩ =
      some ⟨⟨next index, out⟩, memory⟩ ∧ Ready top lane out memory input := by
  obtain ⟨stack, addr, rep⟩ := ready
  have disp : ∀ i : Fin 8, (site i).disp = UInt32.ofNat i.val - 7 := by decide +kernel
  have small : UInt32.ofNat index.val < 8 := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat']; change index.val % 4294967296 < 8; omega
  obtain ⟨can, _, value⟩ := LoopWindow.read permits rep active small
  have step := LoopByte.run layout runtime index regs data allowed (by rw [addr, disp]; exact can)
    (by rw [stack]; exact access index)
  have keep : ∀ i : Fin 8, (site i).dst ≠ 2 ∧ (site i).dst ≠ 19 := by decide
  have output : registers index regs data = assign (bytes input lane) regs index := by
    funext reg
    unfold registers assign
    split <;> simp only [Wipe.called, loaded, addr, disp, value]
  have memory : saved index regs data = spill top (bytes input lane) data index := by
    have spills : ∀ i : Fin 8, (site i).slot.isSome → (site i).dst = 10 := by decide
    unfold saved spill
    cases eq : (site index).slot with
    | none => rfl
    | some slot => simp [loaded, stack, addr, disp, value, spills index (by simp [eq])]
  rw [output, memory] at step
  refine ⟨step, ?_, ?_, ?_⟩
  · unfold assign; split <;> simp [Wipe.called, (keep index).1.symm, stack]
  · unfold assign; split <;> simp [Wipe.called, (keep index).2.symm, addr]
  · unfold spill
    cases eq : (site index).slot with
    | none => exact rep
    | some slot =>
      have bounded : ∀ i : Fin 8, (site i).slot.getD 0 ≤ 172 := by decide
      have bound : slot ≤ 172 := by simpa [eq] using bounded index
      intro pos fits
      simp only
      rw [LaneSweep.unchanged apart bound (Frame.arena_bound pos fits), rep pos fits]

theorem sweep {fetch : Fetch} (layout : Layout fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : RV32Memory.Writable} (permits : Wipe.Permits allowed) {top lane : UInt32}
    (access : Access allowed top) (apart : LaneSweep.Apart top) (active : lane < 17)
    {regs : Frame.Regs} {data : RV32Memory.Bytes} {input : Buf} (ready : Ready top lane regs data input) :
    let out := indices.foldl (assign (bytes input lane)) regs
    let memory := indices.foldl (spill top (bytes input lane)) data
    RV32Memory.run fetch allowed 69 ⟨⟨0x6006495c, regs⟩, data⟩ =
      some ⟨⟨0x600649da, out⟩, memory⟩ ∧ Ready top lane out memory input := by
  have step := @one fetch layout runtime allowed permits top lane access apart active
  obtain ⟨p0, r1⟩ := step ready 0
  obtain ⟨p1, r2⟩ := step r1 1
  obtain ⟨p2, r3⟩ := step r2 2
  obtain ⟨p3, r4⟩ := step r3 3
  obtain ⟨p4, r5⟩ := step r4 4
  obtain ⟨p5, r6⟩ := step r5 5
  obtain ⟨p6, r7⟩ := step r6 6
  obtain ⟨p7, done⟩ := step r7 7
  have a1 := (RV32Memory.run_append p0 (cost 1)).trans p1
  have a2 := (RV32Memory.run_append a1 (cost 2)).trans p2
  have a3 := (RV32Memory.run_append a2 (cost 3)).trans p3
  have a4 := (RV32Memory.run_append a3 (cost 4)).trans p4
  have a5 := (RV32Memory.run_append a4 (cost 5)).trans p5
  have a6 := (RV32Memory.run_append a5 (cost 6)).trans p6
  exact ⟨(RV32Memory.run_append a6 (cost 7)).trans p7, done⟩

end LeanKey.Machine.LoopSweep

#print axioms LeanKey.Machine.LoopSweep.access
#print axioms LeanKey.Machine.LoopSweep.one
#print axioms LeanKey.Machine.LoopSweep.sweep
