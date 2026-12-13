import verification.RV32WotsBackRegs

set_option autoImplicit false
namespace LeanKey.Machine.WotsGuardTail
open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def slot (i : Fin 36) : UInt32 := 3240 + 18 * i.val.toUInt32

def Code0 (f : Fetch) : Prop :=
  CopyBlock.Call f 0x600669d6 ∧
  fetchInst f 0x600669e2 = some (.li 9 0) ∧
  fetchInst f 0x600669e4 = some (.immediate 10 22 6) ∧
  fetchInst f 0x600669e8 = some (.srli 20 10 16) ∧
  fetchInst f 0x600669ec = none ∧
  storeAt f 0x600669ec = some ⟨18, 8, 753⟩ ∧
  fetchInst f 0x600669f0 = some (.equality false false 20 0 20) ∧
  CopyBlock.Call f 0x600669f4 ∧
  fetchInst f 0x60066a00 = none ∧
  storeAt f 0x60066a00 = none ∧
  stackAt f 0x60066a00 = none ∧
  loadAt f 0x60066a00 = some ⟨26, 9, 6⟩
instance (f) : Decidable (Code0 f) := by unfold Code0; infer_instance

theorem step0 {f : Fetch} (c : Code0 f) (runtime : Loaded f Wipe.boxPC Wipe.boxBytes)
    (live : Frame.Regs) (data : RV32Memory.Bytes) (base : live 18 = Wipe.base)
    (guard : (live 22 + 6) >>> 16 = 0) (readable : Frame.sampleRam (live 26 + 6) = true) :
    let mem := put data (Wipe.base + 753) (live 8).toUInt8
    ∃ r, RV32Memory.run f Frame.sampleRam 22 ⟨⟨0x600669d6,live⟩,data⟩ = some ⟨⟨0x60066a04,r⟩,mem⟩ ∧
      r 2 = live 2 ∧ r 18 = live 18 ∧ r 19 = live 19 ∧ r 24 = live 24 ∧ r 25 = live 25 ∧ r 26 = live 26 ∧ r 22 = live 22 ∧ r 20 = 0 ∧ r 9 = (mem (live 26 + 6)).toUInt32 := by
  dsimp only
  obtain ⟨box, clear, plus, shift, nr, sb, branch, again, nf, ns, nt, lb⟩ := c
  rw [show 22 = 8 + 14 by decide, RV32Memory.run_append (lift_run (BoxCall.call runtime box live) _ data) 14,
    reg_next _ clear, reg_next _ plus, reg_next _ shift, store_next _ nr sb (by change Frame.sampleRam (live 18 + 753) = true; rw [base]; decide), reg_next _ branch]
  change (_ >>> UInt32.ofNat (16 : Fin 32).val = 0) at guard
  simp only [execute, write, UInt32.reduceAdd, State.write, Fin.isValue, ne_eq, Wipe.called, State.read,
    Fin.reduceEq, ↓reduceIte, not_false_eq_true, and_false, and_self, guard, decide_true, Bool.false_eq_true]
  change ∃ _, RV32Memory.run f Frame.sampleRam (8 + 1) ⟨⟨0x600669f4,_⟩,_⟩ = _ ∧ _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime again _) _ _) 1, load_next _ nf ns nt lb readable]
  simp only [RV32Memory.run, UInt32.reduceAdd, Fin.isValue, Store.address, State.read, Fin.reduceEq, ↓reduceIte,
    not_false_eq_true, and_false, base]
  exact ⟨_, rfl, rfl, base, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def Code1 (f : Fetch) : Prop :=
  CopyBlock.Call f 0x60066a04 ∧
  fetchInst f 0x60066a10 = some (.li 27 0) ∧
  fetchInst f 0x60066a12 = some (.immediate 10 22 7) ∧
  fetchInst f 0x60066a16 = some (.srli 21 10 16) ∧
  fetchInst f 0x60066a1a = none ∧
  storeAt f 0x60066a1a = some ⟨18, 9, 754⟩ ∧
  fetchInst f 0x60066a1e = some (.equality false false 21 0 20) ∧
  CopyBlock.Call f 0x60066a22 ∧
  fetchInst f 0x60066a2e = none ∧
  storeAt f 0x60066a2e = none ∧
  stackAt f 0x60066a2e = none ∧
  loadAt f 0x60066a2e = some ⟨26, 27, 7⟩
instance (f) : Decidable (Code1 f) := by unfold Code1; infer_instance

theorem step1 {f : Fetch} (c : Code1 f) (runtime : Loaded f Wipe.boxPC Wipe.boxBytes)
    (live : Frame.Regs) (data : RV32Memory.Bytes) (base : live 18 = Wipe.base)
    (guard : (live 22 + 7) >>> 16 = 0) (readable : Frame.sampleRam (live 26 + 7) = true) :
    let mem := put data (Wipe.base + 754) (live 9).toUInt8
    ∃ r, RV32Memory.run f Frame.sampleRam 22 ⟨⟨0x60066a04,live⟩,data⟩ = some ⟨⟨0x60066a32,r⟩,mem⟩ ∧
      r 2 = live 2 ∧ r 18 = live 18 ∧ r 19 = live 19 ∧ r 24 = live 24 ∧ r 25 = live 25 ∧ r 26 = live 26 ∧ r 22 = live 22 ∧ r 20 = live 20 ∧ r 21 = 0 ∧ r 27 = (mem (live 26 + 7)).toUInt32 := by
  dsimp only
  obtain ⟨box, clear, plus, shift, nr, sb, branch, again, nf, ns, nt, lb⟩ := c
  rw [show 22 = 8 + 14 by decide, RV32Memory.run_append (lift_run (BoxCall.call runtime box live) _ data) 14,
    reg_next _ clear, reg_next _ plus, reg_next _ shift, store_next _ nr sb (by change Frame.sampleRam (live 18 + 754) = true; rw [base]; decide), reg_next _ branch]
  change (_ >>> UInt32.ofNat (16 : Fin 32).val = 0) at guard
  simp only [execute, write, UInt32.reduceAdd, State.write, Fin.isValue, ne_eq, Wipe.called, State.read,
    Fin.reduceEq, ↓reduceIte, not_false_eq_true, and_false, and_self, guard, decide_true, Bool.false_eq_true]
  change ∃ _, RV32Memory.run f Frame.sampleRam (8 + 1) ⟨⟨0x60066a22,_⟩,_⟩ = _ ∧ _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime again _) _ _) 1, load_next _ nf ns nt lb readable]
  simp only [RV32Memory.run, UInt32.reduceAdd, Fin.isValue, Store.address, State.read, Fin.reduceEq, ↓reduceIte,
    not_false_eq_true, and_false, base]
  exact ⟨_, rfl, rfl, base, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def Code2 (f : Fetch) : Prop :=
  CopyBlock.Call f 0x60066a32 ∧
  fetchInst f 0x60066a3e = some (.li 9 0) ∧
  fetchInst f 0x60066a40 = some (.immediate 10 22 8) ∧
  fetchInst f 0x60066a44 = some (.srli 23 10 16) ∧
  fetchInst f 0x60066a48 = none ∧
  storeAt f 0x60066a48 = some ⟨18, 27, 755⟩ ∧
  fetchInst f 0x60066a4c = some (.equality false false 23 0 20) ∧
  CopyBlock.Call f 0x60066a50 ∧
  fetchInst f 0x60066a5c = none ∧
  storeAt f 0x60066a5c = none ∧
  stackAt f 0x60066a5c = none ∧
  loadAt f 0x60066a5c = some ⟨26, 9, 8⟩
instance (f) : Decidable (Code2 f) := by unfold Code2; infer_instance

theorem step2 {f : Fetch} (c : Code2 f) (runtime : Loaded f Wipe.boxPC Wipe.boxBytes)
    (live : Frame.Regs) (data : RV32Memory.Bytes) (base : live 18 = Wipe.base)
    (guard : (live 22 + 8) >>> 16 = 0) (readable : Frame.sampleRam (live 26 + 8) = true) :
    let mem := put data (Wipe.base + 755) (live 27).toUInt8
    ∃ r, RV32Memory.run f Frame.sampleRam 22 ⟨⟨0x60066a32,live⟩,data⟩ = some ⟨⟨0x60066a60,r⟩,mem⟩ ∧
      r 2 = live 2 ∧ r 18 = live 18 ∧ r 19 = live 19 ∧ r 24 = live 24 ∧ r 25 = live 25 ∧ r 26 = live 26 ∧ r 22 = live 22 ∧ r 20 = live 20 ∧ r 21 = live 21 ∧ r 23 = 0 ∧ r 9 = (mem (live 26 + 8)).toUInt32 := by
  dsimp only
  obtain ⟨box, clear, plus, shift, nr, sb, branch, again, nf, ns, nt, lb⟩ := c
  rw [show 22 = 8 + 14 by decide, RV32Memory.run_append (lift_run (BoxCall.call runtime box live) _ data) 14,
    reg_next _ clear, reg_next _ plus, reg_next _ shift, store_next _ nr sb (by change Frame.sampleRam (live 18 + 755) = true; rw [base]; decide), reg_next _ branch]
  change (_ >>> UInt32.ofNat (16 : Fin 32).val = 0) at guard
  simp only [execute, write, UInt32.reduceAdd, State.write, Fin.isValue, ne_eq, Wipe.called, State.read,
    Fin.reduceEq, ↓reduceIte, not_false_eq_true, and_false, and_self, guard, decide_true, Bool.false_eq_true]
  change ∃ _, RV32Memory.run f Frame.sampleRam (8 + 1) ⟨⟨0x60066a50,_⟩,_⟩ = _ ∧ _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime again _) _ _) 1, load_next _ nf ns nt lb readable]
  simp only [RV32Memory.run, UInt32.reduceAdd, Fin.isValue, Store.address, State.read, Fin.reduceEq, ↓reduceIte,
    not_false_eq_true, and_false, base]
  exact ⟨_, rfl, rfl, base, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def Code3 (f : Fetch) : Prop :=
  CopyBlock.Call f 0x60066a60 ∧
  fetchInst f 0x60066a6c = some (.li 8 0) ∧
  fetchInst f 0x60066a6e = some (.addi 22 9) ∧
  fetchInst f 0x60066a70 = some (.srli 22 22 16) ∧
  fetchInst f 0x60066a74 = none ∧
  storeAt f 0x60066a74 = some ⟨18, 9, 756⟩ ∧
  fetchInst f 0x60066a78 = some (.li 27 1) ∧
  fetchInst f 0x60066a7a = some (.equality false false 22 0 20) ∧
  CopyBlock.Call f 0x60066a7e ∧
  fetchInst f 0x60066a8a = none ∧
  storeAt f 0x60066a8a = none ∧
  stackAt f 0x60066a8a = none ∧
  loadAt f 0x60066a8a = some ⟨26, 8, 9⟩
instance (f) : Decidable (Code3 f) := by unfold Code3; infer_instance

theorem step3 {f : Fetch} (c : Code3 f) (runtime : Loaded f Wipe.boxPC Wipe.boxBytes)
    (live : Frame.Regs) (data : RV32Memory.Bytes) (base : live 18 = Wipe.base)
    (guard : (live 22 + 9) >>> 16 = 0) (readable : Frame.sampleRam (live 26 + 9) = true) :
    let mem := put data (Wipe.base + 756) (live 9).toUInt8
    ∃ r, RV32Memory.run f Frame.sampleRam 23 ⟨⟨0x60066a60,live⟩,data⟩ = some ⟨⟨0x60066a8e,r⟩,mem⟩ ∧
      r 2 = live 2 ∧ r 18 = live 18 ∧ r 19 = live 19 ∧ r 24 = live 24 ∧ r 25 = live 25 ∧ r 26 = live 26 ∧ r 20 = live 20 ∧ r 21 = live 21 ∧ r 23 = live 23 ∧ r 22 = 0 ∧ r 8 = (mem (live 26 + 9)).toUInt32 ∧ r 27 = 1 := by
  dsimp only
  obtain ⟨box, clear, plus, shift, nr, sb, one, branch, again, nf, ns, nt, lb⟩ := c
  rw [show 23 = 8 + 15 by decide, RV32Memory.run_append (lift_run (BoxCall.call runtime box live) _ data) 15,
    reg_next _ clear, reg_next _ plus, reg_next _ shift, store_next _ nr sb (by change Frame.sampleRam (live 18 + 756) = true; rw [base]; decide), reg_next _ one, reg_next _ branch]
  change (_ >>> UInt32.ofNat (16 : Fin 32).val = 0) at guard
  simp only [execute, write, UInt32.reduceAdd, State.write, Fin.isValue, ne_eq, Wipe.called, State.read,
    Fin.reduceEq, ↓reduceIte, not_false_eq_true, and_false, and_self, guard, decide_true, Bool.false_eq_true]
  change ∃ _, RV32Memory.run f Frame.sampleRam (8 + 1) ⟨⟨0x60066a7e,_⟩,_⟩ = _ ∧ _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime again _) _ _) 1, load_next _ nf ns nt lb readable]
  simp only [RV32Memory.run, UInt32.reduceAdd, Fin.isValue, Store.address, State.read, Fin.reduceEq, ↓reduceIte,
    not_false_eq_true, and_false, base]
  exact ⟨_, rfl, rfl, base, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def Code4 (f : Fetch) : Prop :=
  CopyBlock.Call f 0x60066a8e ∧
  fetchInst f 0x60066a9a = none ∧
  storeAt f 0x60066a9a = some ⟨18, 8, 757⟩
instance (f) : Decidable (Code4 f) := by unfold Code4; infer_instance

theorem step4 {f : Fetch} (c : Code4 f) (runtime : Loaded f Wipe.boxPC Wipe.boxBytes)
    (live : Frame.Regs) (data : RV32Memory.Bytes) (base : live 18 = Wipe.base) :
    let mem := put data (Wipe.base + 757) (live 8).toUInt8
    ∃ r, RV32Memory.run f Frame.sampleRam 9 ⟨⟨0x60066a8e,live⟩,data⟩ = some ⟨⟨0x60066a9e,r⟩,mem⟩ ∧
      r 2 = live 2 ∧ r 18 = live 18 ∧ r 19 = live 19 ∧ r 24 = live 24 ∧ r 25 = live 25 ∧ r 26 = live 26 ∧ r 20 = live 20 ∧ r 21 = live 21 ∧ r 23 = live 23 ∧ r 22 = live 22 ∧ r 27 = live 27 := by
  dsimp only
  obtain ⟨box, nr, sb⟩ := c
  rw [show 9 = 8 + 1 by decide, RV32Memory.run_append (lift_run (BoxCall.call runtime box live) _ data) 1,
    store_next _ nr sb (by change Frame.sampleRam (live 18 + 757) = true; rw [base]; decide)]
  simp only [RV32Memory.run, write, UInt32.reduceAdd, Store.address, State.read, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, Wipe.called, base]
  exact ⟨_, rfl, rfl, base, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end LeanKey.Machine.WotsGuardTail
#print axioms LeanKey.Machine.WotsGuardTail.step0
#print axioms LeanKey.Machine.WotsGuardTail.step1
#print axioms LeanKey.Machine.WotsGuardTail.step2
#print axioms LeanKey.Machine.WotsGuardTail.step3
#print axioms LeanKey.Machine.WotsGuardTail.step4
