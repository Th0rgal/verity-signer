import verification.RV32CopyBlock
import verification.RV32AddressEntry

set_option autoImplicit false

namespace LeanKey.Machine.ParentCopy

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def pc (n : Nat) : UInt32 := 0x600696f8 + (32 * n).toUInt32

def Code (fetch : Fetch) (i : Fin 36) : Prop :=
  let p := pc i.val
  fetchInst fetch p = none ∧ storeAt fetch p = none ∧ stackAt fetch p = none ∧
  loadAt fetch p = some ⟨20, 8, i.val.toUInt32 - 17⟩ ∧ CopyBlock.Call fetch (p + 4) ∧
  fetchInst fetch (p + 16) = none ∧ storeAt fetch (p + 16) = some ⟨9, 8, 740 + i.val.toUInt32⟩ ∧
  (i.val < 35 → CopyBlock.Call fetch (p + 20))

instance (fetch : Fetch) (i : Fin 36) : Decidable (Code fetch i) := by unfold Code; infer_instance

def Kept (before after : Reg → UInt32) : Prop :=
  ∀ r, r ≠ 1 → r ≠ 8 → r ≠ 10 → r ≠ 11 → after r = before r

private theorem move {fetch} {i : Fin 36} (code : Code fetch i)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (allowed : Writable)
    (live : Reg → UInt32) (data : RV32Memory.Bytes)
    (read : allowed (live 20 + (i.val.toUInt32 - 17)) = true)
    (write : allowed (live 9 + (740 + i.val.toUInt32)) = true) :
    ∃ mid, RV32Memory.run fetch allowed 10 ⟨⟨pc i.val, live⟩, data⟩ =
      some ⟨⟨pc i.val + 20, mid⟩, put data (live 9 + (740 + i.val.toUInt32))
        (data (live 20 + (i.val.toUInt32 - 17)))⟩ ∧ Kept live mid := by
  obtain ⟨nr, ns, nt, lb, box, nr', sb, _⟩ := code
  let loaded := (readByte ⟨⟨pc i.val, live⟩, data⟩ ⟨20, 8, i.val.toUInt32 - 17⟩).cpu.regs
  let mid := Wipe.called loaded (pc i.val + 4 + 12)
  refine ⟨mid, ?_, ?_⟩
  · rw [load_next (state := ⟨⟨pc i.val, live⟩, data⟩) (allowed := allowed)
      ⟨20, 8, i.val.toUInt32 - 17⟩ nr ns nt lb (by exact read)]
    change RV32Memory.run fetch allowed (8 + 1) ⟨⟨pc i.val + 4, loaded⟩, data⟩ = _
    rw [RV32Memory.run_append (lift_run (BoxCall.call runtime box loaded) allowed _) 1]
    rw [store_next (state := ⟨⟨pc i.val + 4 + 12, mid⟩, data⟩) (allowed := allowed)
      ⟨9, 8, 740 + i.val.toUInt32⟩ (by simpa only [UInt32.add_assoc, UInt32.reduceAdd] using nr')
      (by simpa only [UInt32.add_assoc, UInt32.reduceAdd] using sb) (by exact write)]
    change some (α := Machine) ⟨⟨pc i.val + 4 + 12 + 4, mid⟩, put data _ (data _).toUInt32.toUInt8⟩ = _
    simp [UInt32.add_assoc]
    rfl
  · intro r h1 h8 h10 h11
    simp [mid, loaded, Wipe.called, readByte, State.write, h1, h8, h10, h11]

private theorem layout : ∀ i : Fin 36, pc i.val + 20 + 12 = pc (i.val + 1) ∧
    i.val.toUInt32 < 36 ∧ (740 + i.val.toUInt32).toNat < arena ∧
    Wipe.base ≤ Wipe.base + (740 + i.val.toUInt32) ∧ Wipe.base + (740 + i.val.toUInt32) < Wipe.limit := by
  decide +kernel

private theorem loop {fetch} (code : ∀ i, Code fetch i) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : Writable} (permits : Wipe.Permits allowed) (src : UInt32) (bound : src ≤ 65500)
    (left n : Nat) (count : n + left = 35) (live : Reg → UInt32) (data : RV32Memory.Bytes)
    (base : live 9 = Wipe.base) (ptr : live 20 = Wipe.base + src + 17)
    (buf : Buf) (rep : Frame.Represents data buf) :
    ∃ last result, RV32Memory.run fetch allowed (18 * left + 10) ⟨⟨pc n, live⟩, data⟩ =
      some ⟨⟨0x60069b6c, last⟩, result⟩ ∧ Kept live last ∧
      Frame.Represents result (copyLoop buf src 740 36 n.toUInt32) ∧
      ∀ addr, Wipe.limit ≤ addr → result addr = data addr := by
  let i : Fin 36 := ⟨n, by omega⟩
  obtain ⟨next, more, dst, dlo, dhi⟩ := layout i
  have fits : (src + n.toUInt32).toNat < arena := by
    change src.toNat ≤ 65500 at bound
    change _ < 65536
    rw [UInt32.toNat_add, UInt32.toNat_ofNat']; omega
  have slo : Wipe.base ≤ Wipe.base + (src + n.toUInt32) := by
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_add]
    change 1627389952 ≤ (1627389952 + _) % 4294967296
    change _ < 65536 at fits
    omega
  have shi := Frame.arena_bound _ fits
  rw [UInt32.ofNat_toNat] at shi
  have addr : live 20 + (i.val.toUInt32 - 17) = Wipe.base + (src + n.toUInt32) := by
    rw [ptr, UInt32.add_assoc, UInt32.add_comm 17, UInt32.sub_add_cancel, UInt32.add_assoc]
  obtain ⟨mid, moved, kept⟩ := move (code i) runtime allowed live data
    (addr ▸ permits _ slo shi) (base.symm ▸ permits _ dlo dhi)
  have value := rep _ fits
  rw [UInt32.ofNat_toNat, ← _root_.Spec.Fast.load_at _ _ fits] at value
  rw [addr, base, value] at moved
  let m := put data (Wipe.base + (740 + n.toUInt32)) (load buf (src + n.toUInt32))
  have represented := Frame.store_byte rep _ (load buf (src + n.toUInt32)) dst
  have above (a : UInt32) (h : Wipe.limit ≤ a) : m a = data a := by
    apply ite_eq_right
    intro eq; subst a; exact (UInt32.not_lt.mpr h) dhi
  rw [copyLoop, dite_eq_left more]
  cases left with
  | zero =>
    have eq : n = 35 := by omega
    subst n
    rw [copyLoop, dite_eq_right (by decide)]
    exact ⟨mid, m, moved, kept, represented, above⟩
  | succ left =>
    have box := (code i).2.2.2.2.2.2.2 (by change n < 35; omega)
    have call := lift_run (BoxCall.call runtime box mid) allowed m
    rw [next] at call
    let r := Wipe.called mid (pc (n + 1))
    have stable : Kept live r := by
      intro k h1 h8 h10 h11
      simpa only [r, Wipe.called, h1, h10, h11, ↓reduceIte] using kept k h1 h8 h10 h11
    obtain ⟨last, result, tail, same, final, high⟩ := loop code runtime permits src bound left (n + 1)
      (by omega) r m ((stable 9 (by decide) (by decide) (by decide) (by decide)).trans base)
      ((stable 20 (by decide) (by decide) (by decide) (by decide)).trans ptr) _ represented
    refine ⟨last, result, ?_, ?_, ?_, fun a h => (high a h).trans (above a h)⟩
    · rw [show 18 * (left + 1) + 10 = (10 + 8) + (18 * left + 10) by omega]
      exact (RV32Memory.run_append ((RV32Memory.run_append moved 8).trans call) _).trans tail
    · intro k h1 h8 h10 h11
      exact (same k h1 h8 h10 h11).trans (stable k h1 h8 h10 h11)
    · rw [show (n + 1).toUInt32 = n.toUInt32 + 1 from UInt32.ofNat_add n 1] at final
      exact final
termination_by left

theorem run {fetch} (code : ∀ i, Code fetch i) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : Writable} (permits : Wipe.Permits allowed) (src : UInt32) (_lower : 4000 ≤ src)
    (bound : src ≤ 65500) (live : Reg → UInt32) (data : RV32Memory.Bytes)
    (base : live 9 = Wipe.base) (ptr : live 20 = Wipe.base + src + 17)
    (buf : Buf) (rep : Frame.Represents data buf) :
    ∃ last result, RV32Memory.run fetch allowed 640 ⟨⟨0x600696f8, live⟩, data⟩ =
      some ⟨⟨0x60069b6c, last⟩, result⟩ ∧ Kept live last ∧
      Frame.Represents result (copy buf src 740 36) ∧
      ∀ addr, Wipe.limit ≤ addr → result addr = data addr := by
  unfold copy
  have limit : src ≤ 65536 := UInt32.le_trans bound (by decide)
  have room : 36 ≤ 65536 - src := by
    change src.toNat ≤ 65500 at bound
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_sub_of_le _ _ limit]
    simp only [UInt32.reduceToNat]; omega
  rw [ite_eq_left (by simp [limit, room])]
  exact loop code runtime permits src bound 35 0 rfl live data base ptr buf rep

end LeanKey.Machine.ParentCopy

#print axioms LeanKey.Machine.ParentCopy.Code
#print axioms LeanKey.Machine.ParentCopy.run
