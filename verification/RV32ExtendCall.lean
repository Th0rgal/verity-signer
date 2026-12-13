import verification.RV32LeafCopyBlock
import verification.RV32AddressEntry

set_option autoImplicit false

namespace LeanKey.Machine.ExtendCall

open LeanNative LeanNative.RV32Leaf LeanKey.Fast

def pc (n : Nat) : UInt32 := 0x60070e1a + (32 * n).toUInt32

def ByteCode (fetch : Fetch) (i : Fin 32) :=
  LeafCopy.Block fetch (pc i.val) 8 8 9 (400 + i.val.toUInt32) (740 + i.val.toUInt32)

instance (fetch i) : Decidable (ByteCode fetch i) := by unfold ByteCode; infer_instance

def Kept (before after : Reg → UInt32) : Prop :=
  ∀ r, r ≠ 1 → r ≠ 10 → r ≠ 11 → r ≠ 9 → after r = before r

private theorem layout : ∀ i : Fin 32, let n := i.val
    pc n + 32 = pc (n + 1) ∧ n.toUInt32 < 32 ∧
    (400 + n.toUInt32).toNat < arena ∧ (740 + n.toUInt32).toNat < arena ∧
    Wipe.base ≤ Wipe.base + (400 + n.toUInt32) ∧ Wipe.base + (400 + n.toUInt32) < Wipe.limit ∧
    Wipe.base ≤ Wipe.base + (740 + n.toUInt32) ∧ Wipe.base + (740 + n.toUInt32) < Wipe.limit := by
  decide +kernel

private theorem loop {fetch : Fetch} (code : ∀ i : Fin 32, ByteCode fetch i)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) (left n : Nat) (total : n + left = 32)
    (live : Frame.Regs) (base : live 8 = Wipe.base) (data : RV32Memory.Bytes)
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
    exact ⟨live, data, rfl, fun _ _ _ _ _ => rfl, rep, fun _ _ => rfl⟩
  | succ left ih =>
    let i : Fin 32 := ⟨n, by omega⟩
    obtain ⟨next, more, src, dst, lo, hi, lo', hi'⟩ := layout i
    have step := LeafCopy.blockRun (code i) runtime allowed live data
      (by unfold LeafCopy.Stable; decide) (by unfold LeafCopy.Stable; decide)
      (by unfold LeafCopy.Stable; decide) (by decide)
      (by rw [base]; exact permits _ lo hi) (by rw [base]; exact permits _ lo' hi')
    dsimp only at step
    rw [base, next] at step
    have read := rep _ src
    rw [UInt32.ofNat_toNat, ← _root_.Spec.Fast.load_at _ _ src] at read
    rw [read] at step
    let mid := LeafCopy.registers live (pc n + 28) 9 (load input (400 + n.toUInt32))
    have stable : Kept live mid := by
      intro r link a0 a1 s1
      simp [mid, LeafCopy.registers, Wipe.called, link, a0, a1, s1]
    have ptr := (stable 8 (by decide) (by decide) (by decide) (by decide)).trans base
    obtain ⟨last, result, tail, kept, represented, above⟩ := ih (n + 1) (by omega) mid ptr _ _
      (Frame.store_byte rep _ (load input (400 + n.toUInt32)) dst)
    refine ⟨last, result, ?_, ?_, ?_, ?_⟩
    · rw [show 18 * (left + 1) = 18 + 18 * left by omega]
      exact (RV32Memory.run_append step _).trans tail
    · intro r h1 h10 h11 h9
      exact (kept r h1 h10 h11 h9).trans (stable r h1 h10 h11 h9)
    · rw [copyLoop, dite_eq_left more]
      rw [show (n + 1).toUInt32 = n.toUInt32 + 1 from UInt32.ofNat_add n 1] at represented
      exact represented
    · intro addr outside
      rw [above addr outside, RV32Memory.put, ite_eq_right (by
        intro eq; subst addr; exact (UInt32.not_lt.mpr outside) hi')]

def AddressCode (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60070e06 = some (.li 11 2) ∧
  fetchInst fetch 0x60070e08 = some (.li 13 8) ∧
  fetchInst fetch 0x60070e0a = some (.li 12 0) ∧
  fetchInst fetch 0x60070e0c = some (.li 14 0) ∧
  fetchInst fetch 0x60070e0e = some (.li 15 0) ∧
  fetchInst fetch 0x60070e10 = some (.li 16 0) ∧
  fetchInst fetch 0x60070e12 = some (.auipc 1 0xffff5000) ∧
  fetchInst fetch 0x60070e16 = some (.jalr 1 1 (0 - 0x3a6))

instance (fetch) : Decidable (AddressCode fetch) := by unfold AddressCode; infer_instance

def addressRegs (live : Frame.Regs) (r : Reg) : UInt32 :=
  if r = 1 then 0x60070e1a else
  if r = 11 then 2 else
  if r = 12 then 0 else
  if r = 13 then 8 else
  if r = 14 then 0 else
  if r = 15 then 0 else
  if r = 16 then 0 else live r

theorem addressCall {fetch} (code : AddressCode fetch) (allowed : RV32Memory.Writable)
    (live : Frame.Regs) (data : RV32Memory.Bytes) :
    RV32Memory.run fetch allowed 8 ⟨⟨0x60070e06, live⟩, data⟩ =
      some ⟨⟨0x60065a6c, addressRegs live⟩, data⟩ := by
  apply RV32Memory.lift_run
  obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7⟩ := code
  rw [run_next i0, run_next i1, run_next i2, run_next i3, run_next i4, run_next i5, run_next i6, run_next i7]
  simp [RV32Leaf.run, execute, State.read, State.write]
  refine ⟨by decide, ?_⟩
  funext r
  by_cases h1 : r = 1
  · subst r; rfl
  by_cases h11 : r = 11
  · subst r; rfl
  by_cases h12 : r = 12
  · subst r; rfl
  by_cases h13 : r = 13
  · subst r; rfl
  by_cases h14 : r = 14
  · subst r; rfl
  by_cases h15 : r = 15
  · subst r; rfl
  by_cases h16 : r = 16
  · subst r; rfl
  simp [addressRegs, *]

def SpongeCode (fetch : Fetch) : Prop :=
  fetchInst fetch 0x6007121a = some (.li 10 4096) ∧
  fetchInst fetch 0x6007121c = some (.immediate 13 10 0xffffff3c) ∧
  fetchInst fetch 0x60071220 = some (.li 10 31) ∧
  fetchInst fetch 0x60071222 = some (.immediate 11 0 700) ∧
  fetchInst fetch 0x60071226 = some (.immediate 12 0 72) ∧
  fetchInst fetch 0x6007122a = some (.immediate 14 0 144) ∧
  fetchInst fetch 0x6007122e = some (.compact .add 15 0 8) ∧
  fetchInst fetch 0x60071230 = some (.auipc 1 0xffff4000) ∧
  fetchInst fetch 0x60071234 = some (.jalr 1 1 0xfffffba6)

instance (fetch) : Decidable (SpongeCode fetch) := by unfold SpongeCode; infer_instance

def spongeRegs (live : Frame.Regs) (r : Reg) : UInt32 :=
  if r = 1 then 0x60071238 else
  if r = 10 then 31 else
  if r = 11 then 700 else
  if r = 12 then 72 else
  if r = 13 then 3900 else
  if r = 14 then 144 else
  if r = 15 then live 8 else live r

theorem spongeCall {fetch} (code : SpongeCode fetch) (allowed : RV32Memory.Writable)
    (live : Frame.Regs) (data : RV32Memory.Bytes) :
    RV32Memory.run fetch allowed 9 ⟨⟨0x6007121a, live⟩, data⟩ =
      some ⟨⟨0x60064dd6, spongeRegs live⟩, data⟩ := by
  apply RV32Memory.lift_run
  obtain ⟨i0, i1, i2, i3, i4, i5, i6, i7, i8⟩ := code
  rw [run_next i0, run_next i1, run_next i2]
  simp [execute, State.read, State.write]
  rw [run_next i3, run_next i4, run_next i5, run_next i6, run_next i7, run_next i8]
  simp [RV32Leaf.run, execute, State.read, State.write, Op.eval]
  funext r
  by_cases h1 : r = 1
  · subst r; rfl
  by_cases h10 : r = 10
  · subst r; rfl
  by_cases h11 : r = 11
  · subst r; rfl
  by_cases h12 : r = 12
  · subst r; rfl
  by_cases h13 : r = 13
  · subst r; rfl
  by_cases h14 : r = 14
  · subst r; rfl
  by_cases h15 : r = 15
  · subst r; rfl
  simp [spongeRegs, *]

theorem run {fetch : Fetch} (bytes : ∀ i, ByteCode fetch i) (site : SpongeCode fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : RV32Memory.Writable}
    (permits : Wipe.Permits allowed) (live : Frame.Regs) (base : live 8 = Wipe.base)
    (data : RV32Memory.Bytes) (buf : Buf) (rep : Frame.Represents data buf) :
    ∃ mid result, RV32Memory.run fetch allowed 585 ⟨⟨0x60070e1a, live⟩, data⟩ =
      some ⟨⟨0x60064dd6, spongeRegs mid⟩, result⟩ ∧ Kept live mid ∧
      spongeRegs mid 15 = Wipe.base ∧ spongeRegs mid 2 = live 2 ∧
      Frame.Represents result (copy buf 400 740 32) ∧
      ∀ addr, Wipe.limit ≤ addr → result addr = data addr := by
  obtain ⟨mid, result, moved, kept, represented, high⟩ := loop bytes runtime permits 32 0 rfl live base data buf rep
  refine ⟨mid, result, (RV32Memory.run_append moved 9).trans (spongeCall site allowed mid result), kept,
    (kept 8 (by decide) (by decide) (by decide) (by decide)).trans base,
    kept 2 (by decide) (by decide) (by decide) (by decide), ?_, high⟩
  rw [copy, ite_eq_left (by decide)]; exact represented

end LeanKey.Machine.ExtendCall

#print axioms LeanKey.Machine.ExtendCall.AddressCode
#print axioms LeanKey.Machine.ExtendCall.ByteCode
#print axioms LeanKey.Machine.ExtendCall.SpongeCode
#print axioms LeanKey.Machine.ExtendCall.addressCall
#print axioms LeanKey.Machine.ExtendCall.spongeCall
#print axioms LeanKey.Machine.ExtendCall.run
