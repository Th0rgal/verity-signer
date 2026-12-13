import verification.RV32CopyBlock
import verification.RV32AddressEntry

set_option autoImplicit false

namespace LeanKey.Machine.RootCopy

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def pc (n : Nat) : UInt32 := 0x60069bc6 + (32 * n).toUInt32

def ByteCode (fetch : Fetch) (i : Fin 18) : Prop :=
  let p := pc i.val
  fetchInst fetch p = none ∧ storeAt fetch p = none ∧ stackAt fetch p = none ∧
  loadAt fetch p = some ⟨23, 8, i.val.toUInt32⟩ ∧ CopyBlock.Call fetch (p + 4) ∧
  fetchInst fetch (p + 16) = none ∧ storeAt fetch (p + 16) = some ⟨9, 8, 610 + i.val.toUInt32⟩ ∧
  (i.val < 17 → CopyBlock.Call fetch (p + 20))

instance (fetch : Fetch) (i : Fin 18) : Decidable (ByteCode fetch i) := by unfold ByteCode; infer_instance

def Kept (before after : Reg → UInt32) : Prop :=
  ∀ r, r ≠ 1 → r ≠ 8 → r ≠ 10 → r ≠ 11 → after r = before r

private theorem move {fetch} {i : Fin 18} (code : ByteCode fetch i)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (allowed : Writable)
    (live : Reg → UInt32) (data : RV32Memory.Bytes)
    (read : allowed (live 23 + i.val.toUInt32) = true)
    (write : allowed (live 9 + (610 + i.val.toUInt32)) = true) :
    ∃ mid, RV32Memory.run fetch allowed 10 ⟨⟨pc i.val, live⟩, data⟩ =
      some ⟨⟨pc i.val + 20, mid⟩, put data (live 9 + (610 + i.val.toUInt32))
        (data (live 23 + i.val.toUInt32))⟩ ∧ Kept live mid := by
  obtain ⟨nr, ns, nt, lb, box, nr', sb, _⟩ := code
  let loaded := (readByte ⟨⟨pc i.val, live⟩, data⟩ ⟨23, 8, i.val.toUInt32⟩).cpu.regs
  let mid := Wipe.called loaded (pc i.val + 4 + 12)
  refine ⟨mid, ?_, ?_⟩
  · rw [load_next (state := ⟨⟨pc i.val, live⟩, data⟩) (allowed := allowed)
      ⟨23, 8, i.val.toUInt32⟩ nr ns nt lb (by exact read)]
    change RV32Memory.run fetch allowed (8 + 1) ⟨⟨pc i.val + 4, loaded⟩, data⟩ = _
    rw [RV32Memory.run_append (lift_run (BoxCall.call runtime box loaded) allowed _) 1]
    rw [store_next (state := ⟨⟨pc i.val + 4 + 12, mid⟩, data⟩) (allowed := allowed)
      ⟨9, 8, 610 + i.val.toUInt32⟩ (by simpa only [UInt32.add_assoc, UInt32.reduceAdd] using nr')
      (by simpa only [UInt32.add_assoc, UInt32.reduceAdd] using sb) (by exact write)]
    change some (α := Machine) ⟨⟨pc i.val + 4 + 12 + 4, mid⟩, put data _ (data _).toUInt32.toUInt8⟩ = _
    simp [UInt32.add_assoc]
    rfl
  · intro r h1 h8 h10 h11
    simp [mid, loaded, Wipe.called, readByte, State.write, h1, h8, h10, h11]

private theorem layout : ∀ i : Fin 18, pc i.val + 20 + 12 = pc (i.val + 1) ∧
    i.val.toUInt32 < 18 ∧ (610 + i.val.toUInt32).toNat < arena ∧
    Wipe.base ≤ Wipe.base + (610 + i.val.toUInt32) ∧ Wipe.base + (610 + i.val.toUInt32) < Wipe.limit := by
  decide +kernel

private theorem loop {fetch} (code : ∀ i, ByteCode fetch i) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : Writable} (permits : Wipe.Permits allowed)
    (left n : Nat) (count : n + left = 17) (live : Reg → UInt32) (data : RV32Memory.Bytes)
    (base : live 9 = Wipe.base) (ptr : live 23 = Wipe.base + 65476)
    (buf : Buf) (rep : Frame.Represents data buf) :
    ∃ last result, RV32Memory.run fetch allowed (18 * left + 10) ⟨⟨pc n, live⟩, data⟩ =
      some ⟨⟨0x60069dfa, last⟩, result⟩ ∧ Kept live last ∧
      Frame.Represents result (copyLoop buf 65476 610 18 n.toUInt32) ∧
      ∀ addr, Wipe.limit ≤ addr → result addr = data addr := by
  let i : Fin 18 := ⟨n, by omega⟩
  obtain ⟨next, more, dst, dlo, dhi⟩ := layout i
  have fits : ((65476 : UInt32) + n.toUInt32).toNat < arena :=
    (by decide +kernel : ∀ i : Fin 18, ((65476 : UInt32) + i.val.toUInt32).toNat < arena) i
  have slo : Wipe.base ≤ Wipe.base + (65476 + n.toUInt32) :=
    (by decide +kernel : ∀ i : Fin 18, Wipe.base ≤ Wipe.base + (65476 + i.val.toUInt32)) i
  have shi := Frame.arena_bound _ fits
  rw [UInt32.ofNat_toNat] at shi
  have addr : live 23 + i.val.toUInt32 = Wipe.base + (65476 + n.toUInt32) := by
    rw [ptr, UInt32.add_assoc]
  obtain ⟨mid, moved, kept⟩ := move (code i) runtime allowed live data
    (addr ▸ permits _ slo shi) (base.symm ▸ permits _ dlo dhi)
  have value := rep _ fits
  rw [UInt32.ofNat_toNat, ← _root_.Spec.Fast.load_at _ _ fits] at value
  rw [addr, base, value] at moved
  let m := put data (Wipe.base + (610 + n.toUInt32)) (load buf (65476 + n.toUInt32))
  have represented := Frame.store_byte rep _ (load buf (65476 + n.toUInt32)) dst
  have above (a : UInt32) (h : Wipe.limit ≤ a) : m a = data a := by
    apply ite_eq_right
    intro eq; subst a; exact (UInt32.not_lt.mpr h) dhi
  rw [copyLoop, dite_eq_left more]
  cases left with
  | zero =>
    have eq : n = 17 := by omega
    subst n
    rw [copyLoop, dite_eq_right (by decide)]
    exact ⟨mid, m, moved, kept, represented, above⟩
  | succ left =>
    have box := (code i).2.2.2.2.2.2.2 (by change n < 17; omega)
    have call := lift_run (BoxCall.call runtime box mid) allowed m
    rw [next] at call
    let r := Wipe.called mid (pc (n + 1))
    have stable : Kept live r := by
      intro k h1 h8 h10 h11
      simpa only [r, Wipe.called, h1, h10, h11, ↓reduceIte] using kept k h1 h8 h10 h11
    obtain ⟨last, result, tail, same, final, high⟩ := loop code runtime permits left (n + 1)
      (by omega) r m ((stable 9 (by decide) (by decide) (by decide) (by decide)).trans base)
      ((stable 23 (by decide) (by decide) (by decide) (by decide)).trans ptr) _ represented
    refine ⟨last, result, ?_, ?_, ?_, fun a h => (high a h).trans (above a h)⟩
    · rw [show 18 * (left + 1) + 10 = (10 + 8) + (18 * left + 10) by omega]
      exact (RV32Memory.run_append ((RV32Memory.run_append moved 8).trans call) _).trans tail
    · intro k h1 h8 h10 h11
      exact (same k h1 h8 h10 h11).trans (stable k h1 h8 h10 h11)
    · rw [show (n + 1).toUInt32 = n.toUInt32 + 1 from UInt32.ofNat_add n 1] at final
      exact final
termination_by left

def HeadCode (fetch : Fetch) : Prop :=
  CopyBlock.Call fetch 0x60069b90 ∧
  fetchInst fetch 0x60069b9c = some (.li 10 65536) ∧
  fetchInst fetch 0x60069b9e = some (.addi 10 (0 - 18)) ∧
  fetchInst fetch 0x60069ba0 = some (.branch false 10 23 24) ∧
  fetchInst fetch 0x60069bb8 = some (.immediate 10 0 0x61000000) ∧
  fetchInst fetch 0x60069bbc = some (.immediate 9 10 0) ∧
  fetchInst fetch 0x60069bc0 = some (.equality false false 8 9 0x260) ∧
  fetchInst fetch 0x60069bc4 = some (.compact .add 23 23 9)

def EndCode (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60069dfa = some (.immediate 10 0 0x61000000) ∧
  fetchInst fetch 0x60069dfe = some (.immediate 10 10 0)

def Code (fetch : Fetch) := HeadCode fetch ∧ (∀ i, ByteCode fetch i) ∧ EndCode fetch

instance (fetch) : Decidable (Code fetch) := by unfold Code HeadCode EndCode; infer_instance

private theorem head {fetch} (code : HeadCode fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (live : Reg → UInt32) (base : live 8 = Wipe.base) (offset : live 23 = 65476) :
    ∃ mid, RV32Leaf.run fetch 15 ⟨0x60069b90, live⟩ = some ⟨0x60069bc6, mid⟩ ∧
      mid 9 = Wipe.base ∧ mid 23 = Wipe.base + 65476 ∧ mid 2 = live 2 := by
  obtain ⟨box, a, b, c, d, e, f, g⟩ := code
  rw [show 15 = 8 + 7 by decide, RV32Leaf.run_append (BoxCall.call runtime box live) 7]
  rw [run_next a, run_next b, run_next c]
  simp [execute, State.read, State.write, Wipe.called, offset,
    show (65476 : UInt32) ≤ 65536 + -18 by decide]
  rw [run_next d, run_next e, run_next f]
  simp [execute, State.read, State.write, base, Wipe.base]
  rw [run_next g]
  simp [RV32Leaf.run, execute, Op.eval, State.read, State.write, offset]

private theorem finish {fetch} (code : EndCode fetch) (live : Reg → UInt32) :
    ∃ last, RV32Leaf.run fetch 2 ⟨0x60069dfa, live⟩ = some ⟨0x60069e02, last⟩ ∧
      last 10 = Wipe.base ∧ last 2 = live 2 := by
  rw [run_next code.1, run_next code.2]
  simp [RV32Leaf.run, execute, State.read, State.write, Wipe.base]

theorem run {fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {allowed : Writable} (permits : Wipe.Permits allowed) (live : Reg → UInt32) (data : RV32Memory.Bytes)
    (base : live 8 = Wipe.base) (src : live 23 = 65476) (buf : Buf) (rep : Frame.Represents data buf) :
    ∃ last result, RV32Memory.run fetch allowed 333 ⟨⟨0x60069b90, live⟩, data⟩ =
      some ⟨⟨0x60069e02, last⟩, result⟩ ∧ last 10 = Wipe.base ∧ last 2 = live 2 ∧
      Frame.Represents result (copy buf 65476 610 18) ∧
      ∀ addr, Wipe.limit ≤ addr → result addr = data addr := by
  obtain ⟨mid, start, dst, ptr, sp⟩ := head code.1 runtime live base src
  obtain ⟨r, mem, copyRun, kept, same, high⟩ := loop code.2.1 runtime permits 17 0 rfl mid data dst ptr buf rep
  obtain ⟨last, ret, value, stack⟩ := finish code.2.2 r
  have through := (RV32Memory.run_append (lift_run start allowed data) 316).trans copyRun
  refine ⟨last, mem, (RV32Memory.run_append through 2).trans (lift_run ret allowed mem),
    value, stack.trans ((kept 2 (by decide) (by decide) (by decide) (by decide)).trans sp), ?_, high⟩
  rw [copy, ite_eq_left (by decide)]; exact same

end LeanKey.Machine.RootCopy

#print axioms LeanKey.Machine.RootCopy.Code
#print axioms LeanKey.Machine.RootCopy.run
