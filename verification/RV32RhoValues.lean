import verification.RV32RhoSelected

set_option autoImplicit false

namespace LeanKey.Machine.RhoValues

open LeanNative LeanNative.RV32Leaf RoundsStack RhoLayout RhoPointers RhoSweep

set_option maxHeartbeats 8000000 in
theorem distinct : ∀ i j : Fin 87, i.val < j.val → dst (i.val + 1) = 10 → dst (j.val + 1) = 10 →
    pos (i.val + 1) + 4 ≤ pos (j.val + 1) ∨ pos (j.val + 1) + 4 ≤ pos (i.val + 1) := by
  decide +kernel

theorem separate (i j : Fin 87) (early : i.val < j.val) (first : dst (i.val + 1) = 10)
    (second : dst (j.val + 1) = 10) (a b : Fin 4) :
    XorFrame.byteOffset (pos (i.val + 1)).toUInt32 a ≠ XorFrame.byteOffset (pos (j.val + 1)).toUInt32 b := by
  have fits (n : Nat) (small : n ≤ 364) : n.toUInt32.toNat = n :=
    Nat.mod_eq_of_lt (by change n < 4294967296; omega)
  have lo := fits _ ((layout i).2 first).2.1
  have hi := fits _ ((layout j).2 second).2.1
  have bound (k : Fin 87) (saved : dst (k.val + 1) = 10) : (pos (k.val + 1)).toUInt32 ≤ 428 := by
    rw [UInt32.le_iff_toNat_le, fits _ ((layout k).2 saved).2.1]
    exact Nat.le_trans ((layout k).2 saved).2.1 (by decide)
  rcases distinct i j early first second with lt | gt
  · exact Ne.symm (ByteLayout.apart (other := (pos (i.val + 1)).toUInt32) (bound j second)
      (by rw [lo, hi]; exact lt) b a)
  exact ByteLayout.apart (bound i first) (by rw [lo, hi]; exact gt) a b

theorem word (index : Lane) (top : UInt32) (initial : RV32Memory.Machine) (count : Nat)
    (fits : count ≤ 87) (i : Fin 87) (early : i.val < count) (spill : dst (i.val + 1) = 10) :
    RV32Word.load (RhoSweep.result index top initial count).data (top + (pos (i.val + 1)).toUInt32) =
      (initial.data (Wipe.base + offset index (i.val + 1))).toUInt32 := by
  induction count with
  | zero => omega
  | succ count ih =>
    rw [RhoSweep.result]
    simp only [update, slot]
    rcases Nat.lt_succ_iff_lt_or_eq.mp early with lt | eq
    · have prior := ih (by omega) lt
      split
      · rename_i store
        exact (XorFrame.load_other _ _ _ _ _ (separate i ⟨count, fits⟩ lt spill store)).trans prior
      · exact prior
    · subst count
      rw [ite_eq_left spill]
      exact RV32Word.load_store ..

theorem untouched (index : Lane) (top : UInt32) (initial : RV32Memory.Machine) (count : Nat)
    (r : Reg) (stable : r = 19 ∨ r = 23 ∨ r = 25 ∨ r = 26) :
    (RhoSweep.result index top initial count).cpu.regs r = initial.cpu.regs r := by
  induction count with
  | zero => rfl
  | succ count ih =>
    have diff : r ≠ dst (count + 1) := by
      unfold dst; split <;> rcases stable with rfl | rfl | rfl | rfl <;> decide
    rw [RhoSweep.result]
    simp only [update, RhoFetch.regs, diff, and_false, ↓reduceIte, before]
    cases adjust (count + 1) with
    | none => rcases stable with rfl | rfl | rfl | rfl <;> exact ih
    | some kind => cases kind <;> rcases stable with rfl | rfl | rfl | rfl <;> exact ih

private theorem carried (n count : Nat) (early : n < count) (raw : dst n ≠ 10)
    (live : Frame.Regs) (value : UInt32) :
    RhoFetch.regs (before count live) (dst count) value (dst n) = live (dst n) := by
  have valid : n = 48 ∨ n = 49 ∨ n = 86 ∨ n = 87 := by
    unfold dst at raw; split at raw <;> first | contradiction | simp [*]
  have different : dst n ≠ dst count := by
    generalize eq : dst count = target
    unfold dst at eq
    split at eq <;> subst target <;> rcases valid with rfl | rfl | rfl | rfl <;> first | decide | omega
  simp only [RhoFetch.regs, different, and_false, ↓reduceIte, before]
  have high : 48 ≤ n := by rcases valid with rfl | rfl | rfl | rfl <;> decide
  have ordinary : adjust count = none ∨ adjust count = some .plus27 := by
    unfold adjust; split <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; omega)
  rcases ordinary with eq | eq <;> rw [eq] <;> rcases valid with rfl | rfl | rfl | rfl <;> rfl

theorem register (index : Lane) (top : UInt32) (initial : RV32Memory.Machine) (count n : Nat)
    (start : 1 ≤ n) (early : n ≤ count) (raw : dst n ≠ 10) :
    (RhoSweep.result index top initial count).cpu.regs (dst n) =
      (initial.data (Wipe.base + offset index n)).toUInt32 := by
  induction count with
  | zero => omega
  | succ count ih =>
    rw [RhoSweep.result]
    simp only [update]
    rcases Nat.lt_or_eq_of_le early with lt | eq
    · rw [carried n _ lt raw]
      exact ih (by omega)
    · have nonzero : dst n ≠ 0 := by unfold dst; split <;> decide
      rw [← eq]
      simp [RhoFetch.regs, nonzero]

private theorem kept (top : UInt32) (initial : RV32Memory.Machine) (count : Nat) :
    let live := RhoSelected.selected (RhoSweep.result 0 top initial count).cpu.regs
    live 19 = initial.cpu.regs 19 ∧ live 26 = initial.cpu.regs 26 :=
  ⟨untouched _ _ _ _ 19 (by decide), untouched _ _ _ _ 26 (by decide)⟩

theorem operands {allowed : RV32Memory.Writable} {regs : Frame.Regs} (stack : Stack allowed regs)
    {input : Fast.Buf} {final : RV32Memory.Machine} (ready : RhoSelected.Ready regs input final) :
    final.cpu.regs 19 = 0xcccccccd ∧ final.cpu.regs 26 = 2 := by
  obtain ⟨_, _, _, _, _, _, initial, read, _, _, live⟩ := ready
  obtain ⟨_, _, _, _, _, _, _, entry, entered, _, eq⟩ := read
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, prior, written, _, start⟩ := entered
  have word := RhoEntry.multiplier stack written
  have top := written.2.1
  have preserved := kept (sp regs) initial 87
  rw [live, preserved.1, preserved.2, eq]
  change entry.cpu.regs 19 = _ ∧ entry.cpu.regs 26 = _
  rw [start]
  simp [RhoStart.registers, RhoStart.bodyRegs, RhoStart.initial, top, word]

end LeanKey.Machine.RhoValues

#print axioms LeanKey.Machine.RhoValues.distinct
#print axioms LeanKey.Machine.RhoValues.separate
#print axioms LeanKey.Machine.RhoValues.word
#print axioms LeanKey.Machine.RhoValues.register
#print axioms LeanKey.Machine.RhoValues.untouched
#print axioms LeanKey.Machine.RhoValues.operands
