import verification.RV32LeafPublicCopyCode
import verification.RV32AddressEntry

set_option autoImplicit false

namespace LeanKey.Machine.LeafPublicCopy

open LeanNative LeanNative.RV32Leaf LeanKey.Fast

def Kept (before after : Reg → UInt32) : Prop :=
  ∀ r, r ≠ 1 → r ≠ 8 → r ≠ 10 → r ≠ 11 → after r = before r

private theorem layout : ∀ i : Fin 40, let n := i.val
    pc n + 32 = pc (n + 1) ∧ n.toUInt32 < 40 ∧
    (700 + n.toUInt32).toNat < arena ∧ (3200 + n.toUInt32).toNat < arena ∧
    Wipe.base ≤ Wipe.base + (700 + n.toUInt32) ∧ Wipe.base + (700 + n.toUInt32) < Wipe.limit ∧
    Wipe.base ≤ Wipe.base + (3200 + n.toUInt32) ∧ Wipe.base + (3200 + n.toUInt32) < Wipe.limit ∧
    Wipe.base + 2047 + (1153 + n.toUInt32) = Wipe.base + (3200 + n.toUInt32) := by decide +kernel

/-- Sufficient separation to identify the final x10 with the pre-copy stack word plus x21. -/
def StackAbove (top : UInt32) := ∀ j : Fin 4, Wipe.limit ≤ top + 8 + j.val.toUInt32

private theorem loop {fetch : Fetch} (code : ∀ i : Fin 40, Code fetch i)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) (left n : Nat) (total : n + left = 39)
    (live : Frame.Regs) (srcBase : live 9 = Wipe.base) (dstBase : live 26 = Wipe.base + 2047)
    (stack : RV32Memory.wordAllowed allowed (live 2 + 8) = true)
    (data : RV32Memory.Bytes) (input : Buf) (rep : Frame.Represents data input) :
    ∃ last result, RV32Memory.run fetch allowed (18 * left + 20) ⟨⟨pc n, live⟩, data⟩ =
      some ⟨⟨0x6006a7fa, last⟩, result⟩ ∧ Kept live last ∧
      Frame.Represents result (copyLoop input 700 3200 40 n.toUInt32) ∧
      (∀ addr, Wipe.limit ≤ addr → result addr = data addr) ∧
      (StackAbove (live 2) → last 10 = RV32Word.load data (live 2 + 8) + live 21) := by
  induction left generalizing n live data input with
  | zero =>
    simp only [Nat.add_zero] at total
    subst n
    have lastCode : Last fetch := code 39
    obtain ⟨_, _, src, dst, lo, hi, lo', hi', _⟩ := layout 39
    have ran := lastRun lastCode runtime allowed live data
      (by rw [srcBase]; exact permits _ lo hi) (by rw [dstBase]; exact permits _ lo' hi') stack
    rw [srcBase, dstBase] at ran
    have byte := rep _ src
    rw [UInt32.ofNat_toNat, ← _root_.Spec.Fast.load_at _ _ src] at byte
    change data (Wipe.base + 739) = load input 739 at byte
    rw [byte] at ran
    refine ⟨_, _, ran, ?_, ?_, ?_, fun _ => rfl⟩
    · intro r ra tmp a0 a1
      simp [lastRegs, LeafCopy.registers, Wipe.called, *]
    · rw [copyLoop, dite_eq_left (by decide), copyLoop, dite_eq_right (by decide)]
      exact Frame.store_byte rep 3239 (load input 739) dst
    · intro addr outside
      apply ite_eq_right
      intro eq
      subst addr
      exact (UInt32.not_lt.mpr outside) hi'
  | succ left ih =>
    let i : Fin 40 := ⟨n, by omega⟩
    have ordinary : i.val < 39 := by change n < 39; omega
    have block := code i
    rw [Code, ite_eq_left ordinary] at block
    obtain ⟨next, more, src, dst, lo, hi, lo', hi', address⟩ := layout i
    have step := LeafCopy.blockRun block runtime allowed live data
      (by unfold LeafCopy.Stable; decide) (by unfold LeafCopy.Stable; decide)
      (by unfold LeafCopy.Stable; decide) (by decide)
      (by rw [srcBase]; exact permits _ lo hi) (by rw [dstBase, address]; exact permits _ lo' hi')
    dsimp only at step
    rw [srcBase, dstBase, address, next] at step
    have byte := rep _ src
    rw [UInt32.ofNat_toNat, ← _root_.Spec.Fast.load_at _ _ src] at byte
    rw [byte] at step
    let mid := LeafCopy.registers live (pc n + 28) 8 (load input (700 + n.toUInt32))
    let mem := RV32Memory.put data (Wipe.base + (3200 + n.toUInt32)) (load input (700 + n.toUInt32))
    have stable : Kept live mid := by
      intro r ra tmp a0 a1
      simp [mid, LeafCopy.registers, Wipe.called, *]
    have unchanged (addr : UInt32) (outside : Wipe.limit ≤ addr) : mem addr = data addr := by
      apply ite_eq_right
      intro eq
      subst addr
      exact (UInt32.not_lt.mpr outside) hi'
    obtain ⟨last, result, tail, kept, represented, above, last10⟩ :=
      ih (n + 1) (by omega) mid srcBase dstBase stack mem _ (Frame.store_byte rep _ _ dst)
    refine ⟨last, result, ?_, ?_, ?_, fun addr h => (above addr h).trans (unchanged addr h), ?_⟩
    · rw [show 18 * (left + 1) + 20 = 18 + (18 * left + 20) by omega]
      exact (RV32Memory.run_append step _).trans tail
    · intro r ra tmp a0 a1
      exact (kept r ra tmp a0 a1).trans (stable r ra tmp a0 a1)
    · rw [copyLoop, dite_eq_left more]
      rw [show (n + 1).toUInt32 = n.toUInt32 + 1 from UInt32.ofNat_add n 1] at represented
      exact represented
    · intro outside
      rw [last10 outside]
      apply congrArg (· + live 21)
      change RV32Word.load mem (live 2 + 8) = RV32Word.load data (live 2 + 8)
      apply RV32Word.load_congr
      · apply unchanged
        simpa only [show (0 : Fin 4).val.toUInt32 = 0 from rfl, UInt32.add_zero] using outside 0
      · exact unchanged _ (outside 1)
      · exact unchanged _ (outside 2)
      · exact unchanged _ (outside 3)

theorem run {fetch : Fetch} (code : ∀ i : Fin 40, Code fetch i)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) (live : Frame.Regs) (srcBase : live 9 = Wipe.base)
    (dstBase : live 26 = Wipe.base + 2047) (stack : RV32Memory.wordAllowed allowed (live 2 + 8) = true)
    (data : RV32Memory.Bytes) (input : Buf) (rep : Frame.Represents data input) :
    ∃ last result, RV32Memory.run fetch allowed 722 ⟨⟨0x6006a2f6, live⟩, data⟩ =
      some ⟨⟨0x6006a7fa, last⟩, result⟩ ∧ last 9 = Wipe.base ∧ last 22 = live 22 ∧
      Kept live last ∧ Frame.Represents result (copy input 700 3200 40) ∧
      (∀ addr, Wipe.limit ≤ addr → result addr = data addr) ∧
      (StackAbove (live 2) → last 10 = RV32Word.load data (live 2 + 8) + live 21) := by
  obtain ⟨last, result, ran, kept, represented, above, last10⟩ :=
    loop code runtime permits 39 0 rfl live srcBase dstBase stack data input rep
  unfold copy
  rw [ite_eq_left (by decide)]
  exact ⟨last, result, ran, (kept 9 (by decide) (by decide) (by decide) (by decide)).trans srcBase,
    kept 22 (by decide) (by decide) (by decide) (by decide), kept, represented, above, last10⟩

end LeanKey.Machine.LeafPublicCopy

#print axioms LeanKey.Machine.LeafPublicCopy.run
