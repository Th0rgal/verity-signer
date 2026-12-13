import verification.RV32PiGuard

set_option autoImplicit false

namespace LeanKey.Machine.PiInputs

open LeanNative RoundsStack

def index (pos : UInt32) : Nat :=
  if pos = 180 then 24 else if pos = 56 then 79 else if pos = 60 then 80 else
  ((if 276 ≤ pos then 368 else if 184 ≤ pos then 372 else 376) - pos.toNat) / 4

def Inputs (regs : Frame.Regs) (word : UInt32 → UInt32) (bytes : UInt32 → UInt8) : Prop :=
  (∀ pos : UInt32, 36 ≤ pos ∧ pos ≤ 368 ∧ pos.toNat % 4 = 0 →
    word pos = (bytes (RhoPointers.offset 0 (index pos))).toUInt32) ∧
  regs 20 = (bytes 16).toUInt32 ∧ regs 8 = (bytes 17).toUInt32 ∧
  regs 9 = (bytes 182).toUInt32 ∧ regs 22 = (bytes 183).toUInt32

theorem inverse (pos : UInt32) (lo : 36 ≤ pos) (hi : pos ≤ 368)
    (aligned : pos.toNat % 4 = 0) (later : pos ≠ 368) :
    ∃ i : Fin 87, i.val + 1 = index pos ∧
      RhoLayout.dst (i.val + 1) = 10 ∧ (RhoLayout.pos (i.val + 1)).toUInt32 = pos := by
  have table : ∀ k : Fin 83, let p := (36 + 4 * k.val).toUInt32
      let n := index p
      0 < n ∧ n ≤ 87 ∧ RhoLayout.dst n = 10 ∧ (RhoLayout.pos n).toUInt32 = p := by
    decide +kernel
  change 36 ≤ pos.toNat at lo
  change pos.toNat ≤ 368 at hi
  have lt : pos.toNat ≠ 368 := fun eq => later (UInt32.toNat_inj.mp eq)
  let k : Fin 83 := ⟨(pos.toNat - 36) / 4, by omega⟩
  have eq : (36 + 4 * k.val).toUInt32 = pos := by
    apply UInt32.toNat_inj.mp
    change (36 + 4 * ((pos.toNat - 36) / 4)) % 4294967296 = pos.toNat
    omega
  have h := table k
  dsimp only at h
  rw [eq] at h
  obtain ⟨positive, bounded, dst, slot⟩ := h
  let i : Fin 87 := ⟨index pos - 1, by omega⟩
  have n : i.val + 1 = index pos := Nat.sub_add_cancel positive
  exact ⟨i, n, n ▸ dst, n ▸ slot⟩

private theorem assemble {allowed : RV32Memory.Writable} {regs : Frame.Regs} (stack : Stack allowed regs)
    {input : Fast.Buf} {mid prior initial loaded : RV32Memory.Machine}
    (top : mid.cpu.regs 2 = sp regs) (priorTop : prior.cpu.regs 2 = sp regs)
    (rep : Frame.Represents mid.data (ThetaWrite.written (RoundsStart.absorbed input)))
    (read : RhoRead.Ready regs input initial)
    (stored : mid.data = PiGate.saved prior.cpu.regs prior.data)
    (live : mid.cpu.regs = PiGate.registers (PiIndex.registers prior.cpu.regs))
    (good : RhoMemory.Good (sp regs) initial.data prior.data)
    (swept : prior.data = loaded.data) (selectedRegs : prior.cpu.regs = RhoSelected.selected loaded.cpu.regs)
    (words : ∀ i : Fin 87, RhoLayout.dst (i.val + 1) = 10 →
      RV32Word.load loaded.data (sp regs + (RhoLayout.pos (i.val + 1)).toUInt32) =
        (initial.data (Wipe.base + RhoPointers.offset 0 (i.val + 1))).toUInt32)
    (raw : ∀ n : Nat, 1 ≤ n → n ≤ 87 → RhoLayout.dst n ≠ 10 → loaded.cpu.regs (RhoLayout.dst n) =
        (initial.data (Wipe.base + RhoPointers.offset 0 n)).toUInt32) :
    Inputs mid.cpu.regs (fun pos => RV32Word.load mid.data (mid.cpu.regs 2 + pos))
      (ThetaParity.bytes mid.data) := by
  have arena {offset : UInt32} (fits : offset < 200) :
      ThetaParity.bytes mid.data offset = initial.data (Wipe.base + offset) := by
    have below : Wipe.base + offset < Wipe.limit := by
      change offset.toNat < 200 at fits
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add]
      change (1627389952 + offset.toNat) % 4294967296 < 1627455488
      omega
    rw [ThetaParity.bytes, stored, PiGate.saved, priorTop,
      unchanged stack.apart (by decide) below, unchanged stack.apart (by decide) below]
    exact good.1 _ below
  constructor
  · intro pos ⟨lo, hi, aligned⟩
    have bound : pos ≤ 428 := UInt32.le_trans hi (by decide)
    have low : 36 ≤ pos.toNat := lo
    dsimp only
    have keep : RV32Word.load mid.data (mid.cpu.regs 2 + pos) =
        RV32Word.load prior.data (sp regs + pos) := by
      rw [top, stored, PiGate.saved, priorTop,
      XorFrame.load_other _ _ 32 pos _ (ByteLayout.apart bound low),
      XorFrame.load_other _ _ 28 pos _ (ByteLayout.apart bound (by change 32 ≤ pos.toNat; omega))]
    rw [keep]
    by_cases first : pos = 368
    · subst pos
      rw [good.2.2.1, read.2.2.2.1]
      exact (congrArg UInt8.toUInt32 (rep 8 (by decide))).symm
    · obtain ⟨i, n, spill, slot⟩ := inverse pos lo hi aligned first
      rw [← n, arena (RhoPointers.addresses 0 i).2, swept, ← slot]
      exact words i spill
  · have kept (r : LeanNative.RV32Leaf.Reg) (h : r = 20 ∨ r = 8 ∨ r = 9 ∨ r = 22) :
        mid.cpu.regs r = loaded.cpu.regs r := by
      rw [live, selectedRegs]
      generalize loaded.cpu.regs = f
      rcases h with rfl | rfl | rfl | rfl <;> rfl
    rw [kept 20 (by decide), kept 8 (by decide), kept 9 (by decide), kept 22 (by decide),
      arena (offset := 16) (by decide), arena (offset := 17) (by decide),
      arena (offset := 182) (by decide), arena (offset := 183) (by decide)]
    exact ⟨raw 48 (by decide) (by decide) (by decide),
      raw 49 (by decide) (by decide) (by decide),
      raw 86 (by decide) (by decide) (by decide),
      raw 87 (by decide) (by decide) (by decide)⟩

theorem inputs {allowed : RV32Memory.Writable} {regs : Frame.Regs} (stack : Stack allowed regs)
    {input : Fast.Buf} {mid : RV32Memory.Machine} (ready : PiGuard.Ready regs input mid) :
    Inputs mid.cpu.regs (fun pos => RV32Word.load mid.data (mid.cpu.regs 2 + pos))
      (ThetaParity.bytes mid.data) := by
  obtain ⟨_, top, _, _, rep, _, prior, selected, stored, live⟩ := ready
  have priorTop := selected.2.1
  obtain ⟨initial, read, rest⟩ := selected.2.2.2.2.2.2
  let loaded := RhoSweep.result 0 (sp regs) initial 87
  change RhoMemory.Good (sp regs) initial.data prior.data ∧ prior.data = loaded.data ∧
    prior.cpu.regs = RhoSelected.selected loaded.cpu.regs at rest
  obtain ⟨good, swept, selectedRegs⟩ := rest
  exact assemble stack top priorTop rep read stored live good swept selectedRegs
    (fun i spill => RhoValues.word 0 _ initial 87 (by decide) i i.isLt spill)
    (RhoValues.register 0 _ initial 87)

end LeanKey.Machine.PiInputs

#print axioms LeanKey.Machine.PiInputs.inverse
#print axioms LeanKey.Machine.PiInputs.inputs
