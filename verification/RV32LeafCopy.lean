import verification.RV32LeafCopyBlock
import verification.RV32AddressEntry

set_option autoImplicit false

namespace LeanKey.Machine.LeafCopy

open LeanNative LeanNative.RV32Leaf LeanKey.Fast

def Kept (before after : Reg → UInt32) : Prop :=
  ∀ r, r ≠ 1 → r ≠ 10 → r ≠ 11 → r ≠ 8 → r ≠ 24 → after r = before r

private theorem layout : ∀ i : Fin 32, let n := i.val
    pc n + 32 = pc (n + 1) ∧ n.toUInt32 < 32 ∧
    (400 + n.toUInt32).toNat < arena ∧ (740 + n.toUInt32).toNat < arena ∧
    Wipe.base ≤ Wipe.base + (400 + n.toUInt32) ∧ Wipe.base + (400 + n.toUInt32) < Wipe.limit ∧
    Wipe.base ≤ Wipe.base + (740 + n.toUInt32) ∧ Wipe.base + (740 + n.toUInt32) < Wipe.limit := by
  decide +kernel

private theorem loop {fetch : Fetch} (code : ∀ i : Fin 32, Code fetch i)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) (left n : Nat) (total : n + left = 32)
    (live : Frame.Regs) (base : live 9 = Wipe.base) (data : RV32Memory.Bytes)
    (input : Buf) (rep : Frame.Represents data input) :
    ∃ last result, RV32Memory.run fetch allowed (18 * left) ⟨⟨pc n, live⟩, data⟩ =
      some ⟨⟨pc 32, last⟩, result⟩ ∧ Kept live last ∧
      Frame.Represents result (copyLoop input 400 740 32 n.toUInt32) ∧
      ∀ addr, Wipe.limit ≤ addr → result addr = data addr := by
  induction left generalizing n live data input with
  | zero =>
    simp only [Nat.add_zero] at total
    subst n
    rw [copyLoop, dite_eq_right (by decide)]
    exact ⟨live, data, rfl, fun _ _ _ _ _ _ => rfl, rep, fun _ _ => rfl⟩
  | succ left ih =>
    let i : Fin 32 := ⟨n, by omega⟩
    obtain ⟨next, more, src, dst, lo, hi, lo', hi'⟩ := layout i
    have tmp : Stable (temp i.val) ∧ (9 : Reg) ≠ temp i.val := by
      unfold temp
      split <;> unfold Stable <;> decide
    have step := blockRun (code i) runtime allowed live data (by unfold Stable; decide : Stable 9)
      (by unfold Stable; decide : Stable 9) tmp.1 tmp.2
      (by rw [base]; exact permits _ lo hi) (by rw [base]; exact permits _ lo' hi')
    dsimp only at step
    rw [base, next] at step
    have read := rep _ src
    rw [UInt32.ofNat_toNat, ← _root_.Spec.Fast.load_at _ _ src] at read
    rw [read] at step
    let mid := registers live (pc n + 28) (temp n) (load input (400 + n.toUInt32))
    have stable : Kept live mid := by
      intro r link a0 a1 s0 s8
      simp [mid, registers, Wipe.called, temp, link, a0, a1]
      split <;> simp_all
    have ptr := (stable 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans base
    obtain ⟨last, result, tail, kept, represented, above⟩ := ih (n + 1) (by omega) mid ptr _ _
      (Frame.store_byte rep _ (load input (400 + n.toUInt32)) dst)
    refine ⟨last, result, ?_, ?_, ?_, ?_⟩
    · rw [show 18 * (left + 1) = 18 + 18 * left by omega]
      exact (RV32Memory.run_append step _).trans tail
    · intro r h1 h10 h11 h8 h24
      exact (kept r h1 h10 h11 h8 h24).trans (stable r h1 h10 h11 h8 h24)
    · rw [copyLoop, dite_eq_left more]
      rw [show (n + 1).toUInt32 = n.toUInt32 + 1 from UInt32.ofNat_add n 1] at represented
      exact represented
    · intro addr outside
      rw [above addr outside, RV32Memory.put, ite_eq_right (by
        intro eq; subst addr; exact (UInt32.not_lt.mpr outside) hi')]

theorem run {fetch : Fetch} (code : ∀ i : Fin 32, Code fetch i)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) (live : Frame.Regs) (base : live 9 = Wipe.base)
    (data : RV32Memory.Bytes) (input : Buf) (rep : Frame.Represents data input) :
    ∃ last result, RV32Memory.run fetch allowed 576 ⟨⟨0x60069ea6, live⟩, data⟩ =
      some ⟨⟨0x6006a2a6, last⟩, result⟩ ∧ last 9 = Wipe.base ∧ last 22 = live 22 ∧
      Kept live last ∧ Frame.Represents result (copy input 400 740 32) ∧
      ∀ addr, Wipe.limit ≤ addr → result addr = data addr := by
  obtain ⟨last, result, ran, kept, represented, above⟩ := loop code runtime permits 32 0 rfl live base data input rep
  unfold copy
  rw [ite_eq_left (by decide)]
  exact ⟨last, result, ran, (kept 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans base,
    kept 22 (by decide) (by decide) (by decide) (by decide) (by decide), kept, represented, above⟩

end LeanKey.Machine.LeafCopy

#print axioms LeanKey.Machine.LeafCopy.run
