import verification.RV32CopyBlock
import verification.RV32PutDomain
import LeanKey.Fast.Wots

set_option autoImplicit false

namespace LeanKey.Machine.ChainWord

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def Code (fetch : Fetch) : Prop :=
  CopyBlock.Call fetch 0x600659c6 ∧
  fetchInst fetch 0x600659d2 = some (.equality false false 8 20 0x98) ∧
  fetchInst fetch 0x600659d6 = some (.srli 10 9 24) ∧
  fetchInst fetch 0x600659da = none ∧
  storeAt fetch 0x600659da = some ⟨22, 10, 0⟩ ∧
  CopyBlock.Call fetch 0x600659de ∧
  fetchInst fetch 0x600659ea = some (.equality false true 21 24 0x80) ∧
  fetchInst fetch 0x600659ee = some (.srli 10 9 16) ∧
  fetchInst fetch 0x600659f2 = none ∧
  storeAt fetch 0x600659f2 = some ⟨23, 10, 37⟩ ∧
  CopyBlock.Call fetch 0x600659f6 ∧
  fetchInst fetch 0x60065a02 = some (.equality false true 21 25 0x68) ∧
  fetchInst fetch 0x60065a06 = some (.srli 10 9 8) ∧
  fetchInst fetch 0x60065a0a = none ∧
  storeAt fetch 0x60065a0a = some ⟨23, 10, 38⟩ ∧
  CopyBlock.Call fetch 0x60065a0e ∧
  fetchInst fetch 0x60065a1a = some (.equality false true 21 26 0x50) ∧
  fetchInst fetch 0x60065a1e = none ∧
  storeAt fetch 0x60065a1e = some ⟨23, 9, 39⟩

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

abbrev registers (live : Reg → UInt32) := Wipe.called live 0x60065a1a

abbrev written (data : RV32Memory.Bytes) (j : UInt32) := PutWord.written data 736 j

theorem executeWord {fetch : Fetch} (code : Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : Writable} (permits : Wipe.Permits allowed)
    (live : Reg → UInt32) (data : RV32Memory.Bytes)
    (base8 : live 8 = Wipe.base) (base20 : live 20 = Wipe.base) (src21 : live 21 = 700)
    (ptr22 : live 22 = Wipe.base + 736) (ptr23 : live 23 = Wipe.base + 700)
    (cmp24 : live 24 = 65499) (cmp25 : live 25 = 65498) (cmp26 : live 26 = 65497) :
    RV32Memory.run fetch allowed 43 ⟨⟨0x600659c6, live⟩, data⟩ =
      some ⟨⟨0x60065a22, registers live⟩, written data (live 9)⟩ := by
  obtain ⟨c0, b0, s0, n0, w0, c1, b1, s1, n1, w1, c2, b2, s2, n2, w2, c3, b3, n3, w3⟩ := code
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime c0 _) _ _) 35, reg_next _ b0]
  simp [execute, State.read, Wipe.called, base8, base20]
  rw [reg_next _ s0]
  rw [store_next _ n0 w0 (by
    apply permits <;> simp [Store.address, execute, State.read, State.write, Wipe.called, ptr22, Wipe.base, Wipe.limit])]
  simp only [RV32Memory.write, execute, UInt32.reduceAdd]
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime c1 _) _ _) 24, reg_next _ b1]
  simp [execute, State.read, State.write, Wipe.called, src21, cmp24]
  rw [reg_next _ s1]
  rw [store_next _ n1 w1 (by
    apply permits <;> simp [Store.address, execute, State.read, State.write, Wipe.called, ptr23, Wipe.base, Wipe.limit])]
  simp only [RV32Memory.write, execute, UInt32.reduceAdd]
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime c2 _) _ _) 13, reg_next _ b2]
  simp [execute, State.read, State.write, Wipe.called, src21, cmp25]
  rw [reg_next _ s2]
  rw [store_next _ n2 w2 (by
    apply permits <;> simp [Store.address, execute, State.read, State.write, Wipe.called, ptr23, Wipe.base, Wipe.limit])]
  simp only [RV32Memory.write, execute, UInt32.reduceAdd]
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime c3 _) _ _) 2, reg_next _ b3]
  simp [execute, State.read, State.write, Wipe.called, src21, cmp26]
  rw [store_next _ n3 w3 (by
    apply permits <;> simp [Store.address, State.read, Wipe.called, ptr23, Wipe.base, Wipe.limit])]
  simp only [RV32Memory.write, UInt32.reduceAdd]
  simp [RV32Memory.run, Store.address, State.read, Wipe.called, written,
    PutWord.written, ptr22, ptr23, UInt32.add_assoc]
  funext r
  by_cases a : r = 10
  · subst r; rfl
  by_cases b : r = 11
  · subst r; rfl
  by_cases c : r = 1
  · subst r; rfl
  simp [registers, Wipe.called, a, b, c]

private theorem bytes_eq (j : UInt32) (small : j < 15) :
    (j.toUInt64 >>> 24).toUInt8 = (j >>> 24).toUInt8 ∧
    (j.toUInt64 >>> 16).toUInt8 = (j >>> 16).toUInt8 ∧
    (j.toUInt64 >>> 8).toUInt8 = (j >>> 8).toUInt8 ∧ j.toUInt64.toUInt8 = j.toUInt8 := by
  let i : Fin 15 := ⟨j.toNat, UInt32.lt_iff_toNat_lt.mp small⟩
  have eq : j = i.val.toUInt32 := UInt32.ofNat_toNat.symm
  rw [eq]
  exact (by decide +kernel : ∀ i : Fin 15,
    (i.val.toUInt32.toUInt64 >>> 24).toUInt8 = (i.val.toUInt32 >>> 24).toUInt8 ∧
    (i.val.toUInt32.toUInt64 >>> 16).toUInt8 = (i.val.toUInt32 >>> 16).toUInt8 ∧
    (i.val.toUInt32.toUInt64 >>> 8).toUInt8 = (i.val.toUInt32 >>> 8).toUInt8 ∧
    i.val.toUInt32.toUInt64.toUInt8 = i.val.toUInt32.toUInt8) i

theorem refines (data : RV32Memory.Bytes) (buf : Buf) (rep : Frame.Represents data buf)
    (j : UInt32) (small : j < 15) :
    Frame.Represents (written data j) (putBE (wordR wotsRegion (by decide)) j.toUInt64 buf 0) := by
  obtain ⟨b3, b2, b1, b0⟩ := bytes_eq j small
  rw [putBE, dite_eq_left (by decide), putBE, dite_eq_left (by decide), putBE, dite_eq_left (by decide),
    putBE, dite_eq_left (by decide), putBE, dite_eq_right (by decide)]
  change Frame.Represents _ (setB (setB (setB (setB buf 736 (j.toUInt64 >>> 24).toUInt8 _) 737
    (j.toUInt64 >>> 16).toUInt8 _) 738 (j.toUInt64 >>> 8).toUInt8 _) 739 (j.toUInt64 >>> 0).toUInt8 _)
  rw [UInt64.shiftRight_zero, b3, b2, b1, b0]
  exact PutDomain.word .word3 data buf rep j

theorem above (data : RV32Memory.Bytes) (j addr : UInt32) (h : Wipe.limit ≤ addr) :
    written data j addr = data addr := by
  have other (p : UInt32) (below : p < Wipe.limit) : addr ≠ p := by
    intro eq
    exact (UInt32.not_le.mpr below) (eq ▸ h)
  simp [written, PutWord.written, RV32Memory.put, other (Wipe.base + 736) (by decide),
    other (Wipe.base + 737) (by decide), other (Wipe.base + 738) (by decide),
    other (Wipe.base + 739) (by decide)]

theorem run {fetch : Fetch} (code : Code fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : Writable} (permits : Wipe.Permits allowed)
    (live : Reg → UInt32) (data : RV32Memory.Bytes)
    (base8 : live 8 = Wipe.base) (base20 : live 20 = Wipe.base) (src21 : live 21 = 700)
    (ptr22 : live 22 = Wipe.base + 736) (ptr23 : live 23 = Wipe.base + 700)
    (cmp24 : live 24 = 65499) (cmp25 : live 25 = 65498) (cmp26 : live 26 = 65497)
    (small : live 9 < 15) (buf : Buf) (rep : Frame.Represents data buf) :
    RV32Memory.run fetch allowed 43 ⟨⟨0x600659c6, live⟩, data⟩ =
      some ⟨⟨0x60065a22, registers live⟩, written data (live 9)⟩ ∧
    Frame.Represents (written data (live 9))
      (putBE (wordR wotsRegion (by decide)) (live 9).toUInt64 buf 0) ∧
    ∀ addr, Wipe.limit ≤ addr → written data (live 9) addr = data addr :=
  ⟨executeWord code runtime permits live data base8 base20 src21 ptr22 ptr23 cmp24 cmp25 cmp26,
    refines data buf rep _ small, above data _⟩

end LeanKey.Machine.ChainWord

#print axioms LeanKey.Machine.ChainWord.Code
#print axioms LeanKey.Machine.ChainWord.run
