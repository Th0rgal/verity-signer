import verification.RV32CopyBlock
import verification.RV32AddressEntry

set_option autoImplicit false

namespace LeanKey.Machine.AddressCopy

open LeanNative LeanNative.RV32Leaf LeanKey.Fast CopyBlock

private theorem bounds (index : Fin 18) :
    UInt32.ofNat index.val < 18 ∧ (432 + UInt32.ofNat index.val).toNat < arena ∧
    (700 + UInt32.ofNat index.val).toNat < arena ∧
    Wipe.base ≤ Wipe.base + (432 + UInt32.ofNat index.val) ∧
    Wipe.base + (432 + UInt32.ofNat index.val) < Wipe.limit ∧
    Wipe.base ≤ Wipe.base + (700 + UInt32.ofNat index.val) ∧
    Wipe.base + (700 + UInt32.ofNat index.val) < Wipe.limit := by
  revert index; decide

theorem loop {fetch : Fetch} (blocks : ∀ index : Fin 18, Code fetch index.val)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (allowed : RV32Memory.Writable)
    (permits : Wipe.Permits allowed) (left index : Nat) (total : index + left = 18)
    (regs : Frame.Regs) (ptr : regs 8 = Wipe.base) (data : RV32Memory.Bytes)
    (input : Buf) (rep : Frame.Represents data input) :
    ∃ last result, RV32Memory.run fetch allowed (18 * left) ⟨⟨start index, regs⟩, data⟩ =
      some ⟨⟨start 18, last⟩, result⟩ ∧ Preserved regs last ∧ last 8 = Wipe.base ∧
      Frame.Represents result (copyLoop input 432 700 18 (UInt32.ofNat index)) ∧
      ∀ addr, Wipe.limit ≤ addr → result addr = data addr := by
  induction left generalizing index regs data input with
  | zero =>
    rw [Nat.add_zero] at total
    subst index
    rw [copyLoop, dite_eq_right (by decide)]
    exact ⟨regs, data, rfl, fun _ _ => rfl, ptr, rep, fun _ _ => rfl⟩
  | succ left ih =>
    let current : Fin 18 := ⟨index, by omega⟩
    obtain ⟨more, src, dst, low, high, low', high'⟩ := bounds current
    obtain ⟨mid, ran, stable, base⟩ := CopyBlock.run (blocks current) runtime regs data allowed ptr
      (permits _ low high) (permits _ low' high')
    have read := rep _ src
    rw [UInt32.ofNat_toNat, ← _root_.Spec.Fast.load_at _ _ src] at read
    rw [read] at ran
    obtain ⟨last, result, tail, kept, ptr', represented, above⟩ :=
      ih (index + 1) (by omega) mid base _ _ (Frame.store_byte rep _
        (load input (432 + UInt32.ofNat index)) dst)
    refine ⟨last, result, ?_, stable.trans kept, ptr', ?_, ?_⟩
    · rw [Nat.mul_succ, Nat.add_comm, RV32Memory.run_append ran]; exact tail
    · rw [copyLoop, dite_eq_left more]
      rw [UInt32.ofNat_add] at represented
      exact represented
    · intro addr outside
      rw [above addr outside, RV32Memory.put, ite_eq_right (by
        intro eq; subst addr; exact (UInt32.not_lt.mpr outside) high')]

theorem run {fetch : Fetch} (blocks : ∀ index : Fin 18, Code fetch index.val)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (allowed : RV32Memory.Writable)
    (permits : Wipe.Permits allowed) (regs : Frame.Regs) (ptr : regs 8 = Wipe.base)
    (data : RV32Memory.Bytes) (input : Buf) (rep : Frame.Represents data input) :
    ∃ last result, RV32Memory.run fetch allowed 324 ⟨⟨0x60065aa6, regs⟩, data⟩ =
      some ⟨⟨0x60065ce6, last⟩, result⟩ ∧ Preserved regs last ∧ last 8 = Wipe.base ∧
      Frame.Represents result (copy input 432 700 18) ∧
      ∀ addr, Wipe.limit ≤ addr → result addr = data addr := by
  unfold copy
  rw [ite_eq_left (by decide)]
  exact loop blocks runtime allowed permits 18 0 rfl regs ptr data input rep

end LeanKey.Machine.AddressCopy

#print axioms LeanKey.Machine.AddressCopy.run
