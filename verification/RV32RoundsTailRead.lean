import verification.RV32RoundsRead

set_option autoImplicit false

namespace LeanKey.Machine.RoundsTailRead

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Site (fetch : Fetch) (pc : UInt32) (dst : Reg) (off : UInt32) : Prop :=
  CopyBlock.Call fetch pc ∧
  fetchInst fetch (pc + 12) = none ∧ storeAt fetch (pc + 12) = none ∧
  stackAt fetch (pc + 12) = none ∧ loadAt fetch (pc + 12) = none ∧
  wordAt fetch (pc + 12) = some ⟨false, 2, 10, 376⟩ ∧
  fetchInst fetch (pc + 16) = none ∧ storeAt fetch (pc + 16) = none ∧
  stackAt fetch (pc + 16) = none ∧ loadAt fetch (pc + 16) = some ⟨10, dst, off⟩

instance (fetch : Fetch) (pc : UInt32) (dst : Reg) (off : UInt32) :
    Decidable (Site fetch pc dst off) := by unfold Site; infer_instance

def Code (fetch : Fetch) : Prop :=
  RoundsRead.Site fetch 0x60062b7e 21 131 ∧
  RoundsRead.Site fetch 0x60062b8e 8 132 ∧
  RoundsRead.Site fetch 0x60062b9e 23 133 ∧
  Site fetch 0x60062bae 24 134 ∧
  Site fetch 0x60062bc2 26 135 ∧
  Site fetch 0x60062bd6 25 168 ∧
  Site fetch 0x60062bea 27 169 ∧
  Site fetch 0x60062bfe 22 170 ∧
  Site fetch 0x60062c12 18 171 ∧
  Site fetch 0x60062c26 9 172 ∧
  Site fetch 0x60062c3a 19 173 ∧
  Site fetch 0x60062c4e 20 174

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

private def reloaded (regs : Reg → UInt32) (data : Bytes) (pc : UInt32)
    (dst : Reg) (off : UInt32) (r : Reg) : UInt32 :=
  if r ≠ 0 ∧ r = dst then (data (Wipe.base + off)).toUInt32
  else if r = 10 then Wipe.base else Wipe.called regs (pc + 12) r

private theorem one {fetch : Fetch} {pc off : UInt32} {dst : Reg} (site : Site fetch pc dst off)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (allowed : Writable)
    (regs : Reg → UInt32) (data : Bytes) (ptr : RV32Word.load data (regs 2 + 376) = Wipe.base)
    (slot : wordAllowed allowed (regs 2 + 376) = true) (readable : allowed (Wipe.base + off) = true) :
    RV32Memory.run fetch allowed 10 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + 20, reloaded regs data pc dst off⟩, data⟩ := by
  obtain ⟨call, nr, ns, nt, nl, word, lr, ls, lt, load⟩ := site
  let mid : Machine := ⟨⟨pc + 12, Wipe.called regs (pc + 12)⟩, data⟩
  refine (RV32Memory.run_append (lift_run (BoxCall.call runtime call regs) allowed data) 2).trans ?_
  refine (word_next (allowed := allowed) (state := mid) (fuel := 1)
    ⟨false, 2, 10, 376⟩ nr ns nt nl word (by exact slot)).trans ?_
  have stepPC : pc + 12 + 4 = pc + 16 := by rw [UInt32.add_assoc]; rfl
  refine (load_next (allowed := allowed) (state := wordExec mid ⟨false, 2, 10, 376⟩) (fuel := 0)
    ⟨10, dst, off⟩ (by change fetchInst _ (pc + 12 + 4) = _; rwa [stepPC])
    (by change storeAt _ (pc + 12 + 4) = _; rwa [stepPC])
    (by change stackAt _ (pc + 12 + 4) = _; rwa [stepPC])
    (by change loadAt _ (pc + 12 + 4) = _; rwa [stepPC])
    (by change allowed (RV32Word.load data (regs 2 + 376) + off) = true; rwa [ptr])).trans ?_
  simp [RV32Memory.run, mid, readByte, wordExec, Load.address, WordOp.address, State.read,
    State.write, Wipe.called, ptr, UInt32.add_assoc]
  funext r
  by_cases h : r = 10 <;> simp [reloaded, Wipe.called, h]

def registers (regs : Reg → UInt32) (data : Bytes) (r : Reg) : UInt32 :=
  if r = 21 then (data (Wipe.base + 131)).toUInt32 else
  if r = 8 then (data (Wipe.base + 132)).toUInt32 else
  if r = 23 then (data (Wipe.base + 133)).toUInt32 else
  if r = 24 then (data (Wipe.base + 134)).toUInt32 else
  if r = 26 then (data (Wipe.base + 135)).toUInt32 else
  if r = 25 then (data (Wipe.base + 168)).toUInt32 else
  if r = 27 then (data (Wipe.base + 169)).toUInt32 else
  if r = 22 then (data (Wipe.base + 170)).toUInt32 else
  if r = 18 then (data (Wipe.base + 171)).toUInt32 else
  if r = 9 then (data (Wipe.base + 172)).toUInt32 else
  if r = 19 then (data (Wipe.base + 173)).toUInt32 else
  if r = 20 then (data (Wipe.base + 174)).toUInt32 else
  if r = 10 then Wipe.base else Wipe.called regs 0x60062c5a r

theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (regs : Reg → UInt32) (data : Bytes) (base : regs 24 = Wipe.base)
    (ptr : RV32Word.load data (regs 2 + 376) = Wipe.base)
    (slot : wordAllowed allowed (regs 2 + 376) = true) (permits : Wipe.Permits allowed) :
    RV32Memory.run fetch allowed 117 ⟨⟨0x60062b7e, regs⟩, data⟩ =
      some ⟨⟨0x60062c62, registers regs data⟩, data⟩ := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := code
  refine (RV32Memory.run_append (RoundsRead.one s0 runtime allowed _ data (by exact base)
    (permits _ (by decide) (by decide))) 108).trans ?_
  refine (RV32Memory.run_append (RoundsRead.one s1 runtime allowed _ data (by exact base)
    (permits _ (by decide) (by decide))) 99).trans ?_
  refine (RV32Memory.run_append (RoundsRead.one s2 runtime allowed _ data (by exact base)
    (permits _ (by decide) (by decide))) 90).trans ?_
  refine (RV32Memory.run_append (one s3 runtime allowed _ data (by exact ptr) (by exact slot)
    (permits _ (by decide) (by decide))) 80).trans ?_
  refine (RV32Memory.run_append (one s4 runtime allowed _ data (by exact ptr) (by exact slot)
    (permits _ (by decide) (by decide))) 70).trans ?_
  refine (RV32Memory.run_append (one s5 runtime allowed _ data (by exact ptr) (by exact slot)
    (permits _ (by decide) (by decide))) 60).trans ?_
  refine (RV32Memory.run_append (one s6 runtime allowed _ data (by exact ptr) (by exact slot)
    (permits _ (by decide) (by decide))) 50).trans ?_
  refine (RV32Memory.run_append (one s7 runtime allowed _ data (by exact ptr) (by exact slot)
    (permits _ (by decide) (by decide))) 40).trans ?_
  refine (RV32Memory.run_append (one s8 runtime allowed _ data (by exact ptr) (by exact slot)
    (permits _ (by decide) (by decide))) 30).trans ?_
  refine (RV32Memory.run_append (one s9 runtime allowed _ data (by exact ptr) (by exact slot)
    (permits _ (by decide) (by decide))) 20).trans ?_
  refine (RV32Memory.run_append (one s10 runtime allowed _ data (by exact ptr) (by exact slot)
    (permits _ (by decide) (by decide))) 10).trans ?_
  refine (RV32Memory.run_append (one s11 runtime allowed _ data (by exact ptr) (by exact slot)
    (permits _ (by decide) (by decide))) 0).trans ?_
  simp only [RV32Memory.run, Option.some.injEq, Machine.mk.injEq, State.mk.injEq, and_true]
  refine ⟨rfl, ?_⟩
  funext r
  by_cases h0 : r = 0
  · subst r; rfl
  by_cases h1 : r = 1
  · subst r; rfl
  by_cases h10 : r = 10
  · subst r; rfl
  by_cases h11 : r = 11
  · subst r; rfl
  by_cases h21 : r = 21
  · subst r; rfl
  by_cases h8 : r = 8
  · subst r; rfl
  by_cases h23 : r = 23
  · subst r; rfl
  by_cases h24 : r = 24
  · subst r; rfl
  by_cases h26 : r = 26
  · subst r; rfl
  by_cases h25 : r = 25
  · subst r; rfl
  by_cases h27 : r = 27
  · subst r; rfl
  by_cases h22 : r = 22
  · subst r; rfl
  by_cases h18 : r = 18
  · subst r; rfl
  by_cases h9 : r = 9
  · subst r; rfl
  by_cases h19 : r = 19
  · subst r; rfl
  by_cases h20 : r = 20
  · subst r; rfl
  simp [registers, reloaded, RoundsRead.readRegs, Wipe.called, *]

end LeanKey.Machine.RoundsTailRead

#print axioms LeanKey.Machine.RoundsTailRead.run
