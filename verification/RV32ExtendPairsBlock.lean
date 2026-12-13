import verification.RV32CopyBlock
import verification.RV32AddressEntry

set_option autoImplicit false

namespace LeanKey.Machine.ExtendPairs

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def start (i : Fin 8) : UInt32 :=
  0x6007124c + 0x4ae * i.val.toUInt32 + (if i.val = 0 then 0 else 4)

def source (i : Fin 8) (right : Bool) : UInt32 :=
  if right then 3900 + 18 * i.val.toUInt32 else 610

def dest (right : Bool) : UInt32 := if right then 758 else 740

def special (i : Fin 8) (right : Bool) (n : Nat) := right && decide (i.val = 0) && decide (n = 0)

def pc (i : Fin 8) (right : Bool) (n : Nat) : UInt32 :=
  start i + (if right then 576 else 0) + (32 * n).toUInt32 +
    (if right && decide (i.val = 0) && decide (n ≠ 0) then 4 else 0)

def Body (fetch : Fetch) (p : UInt32) (s : Reg) (off dst : UInt32) : Prop :=
  fetchInst fetch p = none ∧ storeAt fetch p = none ∧ stackAt fetch p = none ∧
  loadAt fetch p = some ⟨s, 9, off⟩ ∧ CopyBlock.Call fetch (p + 4) ∧
  fetchInst fetch (p + 16) = none ∧ storeAt fetch (p + 16) = some ⟨8, 9, dst⟩

def Code (fetch : Fetch) (i : Fin 8) (right : Bool) (j : Fin 18) : Prop :=
  let p := pc i right j.val
  CopyBlock.Call fetch p ∧
    (special i right j.val = true → fetchInst fetch (p + 12) = some (.immediate 18 8 2047)) ∧
    Body fetch (p + 12 + (if special i right j.val then 4 else 0)) (if right then 18 else 8)
      ((source i right - (if right then 2047 else 0)) + j.val.toUInt32) (dest right + j.val.toUInt32)

instance (fetch i right j) : Decidable (Code fetch i right j) := by unfold Code Body; infer_instance

def Kept (before after : Frame.Regs) : Prop :=
  ∀ r, r ≠ 1 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 18 → after r = before r

private theorem body {fetch p s off dst} (code : Body fetch p s off dst)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (allowed : Writable)
    (live : Frame.Regs) (data : RV32Memory.Bytes) (nz : s ≠ 0)
    (read : allowed (live s + off) = true) (write : allowed (live 8 + dst) = true) :
    ∃ last, RV32Memory.run fetch allowed 10 ⟨⟨p, live⟩, data⟩ =
      some ⟨⟨p + 20, last⟩, put data (live 8 + dst) (data (live s + off))⟩ ∧
      Kept live last ∧ last 18 = live 18 := by
  obtain ⟨nr, ns, nt, lb, box, nr', sb⟩ := code
  let loaded := (readByte ⟨⟨p, live⟩, data⟩ ⟨s, 9, off⟩).cpu.regs
  let mid := Wipe.called loaded (p + 4 + 12)
  refine ⟨mid, ?_, ?_, rfl⟩
  · rw [load_next (state := ⟨⟨p, live⟩, data⟩) (allowed := allowed) ⟨s, 9, off⟩ nr ns nt lb
      (by simpa [Load.address, State.read, nz] using read)]
    change RV32Memory.run fetch allowed (8 + 1) ⟨⟨p + 4, loaded⟩, data⟩ = _
    rw [RV32Memory.run_append (lift_run (BoxCall.call runtime box loaded) allowed _) 1]
    rw [store_next (state := ⟨⟨p + 4 + 12, mid⟩, data⟩) (allowed := allowed) ⟨8, 9, dst⟩
      (by simpa only [UInt32.add_assoc, UInt32.reduceAdd] using nr')
      (by simpa only [UInt32.add_assoc, UInt32.reduceAdd] using sb) (by exact write)]
    simp [RV32Memory.run, RV32Memory.write, Store.address, mid, loaded, Wipe.called, readByte,
      Load.address, State.read, State.write, nz, UInt32.add_assoc]
  · intro r h1 h9 h10 h11 _
    simp [mid, loaded, Wipe.called, readByte, State.write, h1, h9, h10, h11]

private theorem prefixRun {fetch p} (call : CopyBlock.Call fetch p) (extra : Bool)
    (init : extra = true → fetchInst fetch (p + 12) = some (.immediate 18 8 2047))
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (live : Frame.Regs) :
    ∃ mid, RV32Leaf.run fetch (8 + (if extra then 1 else 0)) ⟨p, live⟩ =
      some ⟨p + 12 + (if extra then 4 else 0), mid⟩ ∧ Kept live mid ∧
      mid 18 = (if extra then live 8 + 2047 else live 18) := by
  have ran := BoxCall.call runtime call live
  cases extra
  · exact ⟨Wipe.called live (p + 12), by simpa using ran,
      fun r h1 _ h10 h11 _ => by simp [Wipe.called, h1, h10, h11], rfl⟩
  · simp only [↓reduceIte]
    rw [RV32Leaf.run_append ran 1, run_next (state := ⟨p + 12, Wipe.called live (p + 12)⟩) (init rfl)]
    refine ⟨_, rfl, ?_, rfl⟩
    intro r h1 _ h10 h11 h18
    simp [State.write, Wipe.called, *]

def Anchored (i : Fin 8) (right : Bool) (n : Nat) (live : Frame.Regs) :=
  right = true → special i right n = false → live 18 = Wipe.base + 2047

theorem step {fetch i right j} (code : Code fetch i right j)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {allowed : Writable} (permits : Wipe.Permits allowed)
    (live : Frame.Regs) (data : RV32Memory.Bytes) (buf : Buf) (rep : Frame.Represents data buf)
    (base : live 8 = Wipe.base) (anchor : Anchored i right j.val live) :
    ∃ last result, RV32Memory.run fetch allowed (18 + (if special i right j.val then 1 else 0))
      ⟨⟨pc i right j.val, live⟩, data⟩ = some ⟨⟨pc i right (j.val + 1), last⟩, result⟩ ∧
      Kept live last ∧ last 18 = (if right then Wipe.base + 2047 else live 18) ∧
      Frame.Represents result (store buf (dest right + j.val.toUInt32) (load buf (source i right + j.val.toUInt32))) ∧
      ∀ addr, Wipe.limit ≤ addr → result addr = data addr := by
  obtain ⟨box, init, site⟩ := code
  obtain ⟨mid, pre, stable, ptr⟩ := prefixRun box (special i right j.val) init runtime live
  have b : mid 8 = Wipe.base := (stable 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans base
  have a : mid 18 = (if right then Wipe.base + 2047 else live 18) := by
    rw [ptr, base]; cases right
    · rfl
    · cases h : special i true j.val
      · exact anchor rfl h
      · rfl
  let src := source i right + j.val.toUInt32
  let dst := dest right + j.val.toUInt32
  have address : mid (if right then 18 else 8) +
      ((source i right - (if right then 2047 else 0)) + j.val.toUInt32) = Wipe.base + src := by
    cases right
    · simp [src, b]
    · simp only [↓reduceIte] at a ⊢
      rw [a, ← UInt32.add_assoc, UInt32.add_assoc Wipe.base, UInt32.add_comm 2047,
        UInt32.sub_add_cancel, UInt32.add_assoc]
  have bounds := (by decide +kernel : ∀ (i : Fin 8) (right : Bool) (j : Fin 18),
    (source i right + j.val.toUInt32).toNat < arena ∧ (dest right + j.val.toUInt32).toNat < arena ∧
    Wipe.base ≤ Wipe.base + (source i right + j.val.toUInt32) ∧
    Wipe.base ≤ Wipe.base + (dest right + j.val.toUInt32) ∧
    pc i right j.val + 12 + (if special i right j.val then 4 else 0) + 20 = pc i right (j.val + 1)) i right j
  obtain ⟨sf, df, sl, dl, next⟩ := bounds
  have sh := Frame.arena_bound _ sf
  have dh := Frame.arena_bound _ df
  rw [UInt32.ofNat_toNat] at sh dh
  obtain ⟨last, ran, kept, p18⟩ := body site runtime allowed mid data (by cases right <;> decide)
    (by rw [address]; exact permits _ sl sh) (by rw [b]; exact permits _ dl dh)
  have value := rep _ sf
  rw [UInt32.ofNat_toNat, ← _root_.Spec.Fast.load_at _ _ sf] at value
  rw [next, address, b] at ran
  change data (Wipe.base + src) = _ at value
  rw [value] at ran
  refine ⟨_, _, ?_, fun r h1 h9 h10 h11 h18 =>
    (kept r h1 h9 h10 h11 h18).trans (stable r h1 h9 h10 h11 h18), p18.trans a,
    Frame.store_byte rep _ _ df, ?_⟩
  · rw [show 18 + (if special i right j.val then 1 else 0) =
        (8 + (if special i right j.val then 1 else 0)) + 10 by omega]
    exact (RV32Memory.run_append (lift_run pre allowed data) 10).trans ran
  · intro addr high
    apply ite_eq_right
    intro eq; subst addr; exact (UInt32.not_lt.mpr high) dh

end LeanKey.Machine.ExtendPairs

#print axioms LeanKey.Machine.ExtendPairs.Code
#print axioms LeanKey.Machine.ExtendPairs.step
