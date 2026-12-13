import verification.RV32WotsBack

set_option autoImplicit false

namespace LeanKey.Machine.WotsNext

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def SetupCode (fetch : Fetch) : Prop :=
  fetchInst fetch 0x600666f8 = some (.li 25 0) ∧
  fetchInst fetch 0x600666fa = some (.li 10 18) ∧
  fetchInst fetch 0x600666fc = some (.alu .mul 10 20 10) ∧
  fetchInst fetch 0x60066700 = none ∧ storeAt fetch 0x60066700 = none ∧
  stackAt fetch 0x60066700 = some ⟨false, 11, 28⟩ ∧
  fetchInst fetch 0x60066702 = some (.compact .add 10 10 11) ∧
  fetchInst fetch 0x60066704 = none ∧ storeAt fetch 0x60066704 = none ∧
  stackAt fetch 0x60066704 = some ⟨true, 10, 12⟩ ∧
  fetchInst fetch 0x60066706 = some (.immediate 9 0 Wipe.base) ∧
  fetchInst fetch 0x6006670a = some (.immediate 24 9 0) ∧
  fetchInst fetch 0x6006670e = some (.jump 24)

instance (f) : Decidable (SetupCode f) := by unfold SetupCode; infer_instance

abbrev top : UInt32 := 0x611fff00
def slot (index : UInt32) := 3240 + 18 * index
def delta (index : UInt32) := 18 * (index - 1)

def Origin (regs : Frame.Regs) (input : Buf) (origin : Machine) (data : RV32Memory.Bytes) :=
  ∃ prior, WotsEntry.Ready regs input origin prior ∧ ∀ addr, top + 76 ≤ addr → data addr = prior.data addr

structure Head (regs : Frame.Regs) (input : Buf) (origin : Machine) (index : UInt32) (s : Machine) : Prop where
  pc : s.cpu.pc = 0x60066726
  first : 1 ≤ index
  active : index < 36
  stack : s.cpu.regs 2 = top
  base : s.cpu.regs 9 = Wipe.base
  current : s.cpu.regs 19 = index
  pointer : s.cpu.regs 24 = Wipe.base + delta index
  offset : s.cpu.regs 25 = delta index
  anchor : RV32Word.load s.data (top + 12) = 3266
  mode : RV32Word.load s.data (top + 16) = 0
  rep : Frame.Represents s.data (LaneResume.snapshot s.data)
  source : wotsChains (LaneResume.snapshot s.data) false index = wotsChains input false 0
  origin : Origin regs input origin s.data

theorem setup {fetch : Fetch} (code : SetupCode fetch) {regs input origin mid}
    (ready : WotsBack.Ready regs input origin mid) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam 9 mid = some final ∧ Head regs input origin 1 final := by
  obtain ⟨pc, sp, _, idx, zero, saved, rep, source, prior, entry, high⟩ := ready
  have anchor : RV32Word.load mid.data (top + 28) = 3266 := saved 1 (by decide)
  have mode : RV32Word.load mid.data (top + 16) = 0 := saved 0 (by decide)
  obtain ⟨li, size, mul, nr, ns, lw, add, nr', ns', sw, upper, mv, jump⟩ := code
  have ran : ∃ live, RV32Memory.run fetch Frame.sampleRam 9 mid =
      some ⟨⟨0x60066726, live⟩, RV32Word.store mid.data (top + 12) 3266⟩ ∧
      live 2 = top ∧ live 9 = Wipe.base ∧ live 19 = 1 ∧ live 24 = Wipe.base ∧ live 25 = 0 := by
    rw [show mid = ⟨⟨0x600666f8, mid.cpu.regs⟩, mid.data⟩ from by rw [← pc]]
    rw [reg_next _ li, reg_next _ size, reg_next _ mul, stack_next _ nr ns lw (by
      change wordAllowed Frame.sampleRam (mid.cpu.regs 2 + 28) = true; rw [sp]; decide),
      reg_next _ add, stack_next _ nr' ns' sw (by
      change wordAllowed Frame.sampleRam (mid.cpu.regs 2 + 12) = true; rw [sp]; decide),
      reg_next _ upper, reg_next _ mv, reg_next _ jump]
    simp [RV32Memory.run, execute, Op.eval, State.read, State.write, stackExec, StackOp.address, zero, sp, idx]
    rw [show RV32Word.load mid.data 1629486876 = 3266 from anchor]
    rfl
  obtain ⟨live, run, stack, base, current, pointer, offset⟩ := ran
  have rep' := WotsHead.stackStore rep 12 3266 (by decide)
  refine ⟨_, run, ⟨rfl, by decide, by decide, stack, base, current, pointer, offset,
    RV32Word.load_store _ _ _, ?_, ?_, ?_, prior, entry, ?_⟩⟩
  · simpa (disch := decide +kernel) only [XorFrame.load_other] using mode
  · rw [LaneResume.recover rep']; exact rep'
  · rw [LaneResume.recover rep']; exact source
  · intro addr h
    change RV32Word.store mid.data (top + 12) 3266 addr = _
    rw [RV32Word.store_other, high addr (UInt32.le_trans (by decide) h)]
    all_goals exact Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le (by decide) h))

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60066726 = none ∧ storeAt fetch 0x60066726 = none ∧
  stackAt fetch 0x60066726 = some ⟨false, 10, 16⟩ ∧
  fetchInst fetch 0x60066728 = some (.equality true true 10 0 42) ∧
  fetchInst fetch 0x60066752 = some (.li 10 15) ∧ fetchInst fetch 0x60066754 = some (.jump 4) ∧
  fetchInst fetch 0x60066758 = none ∧ storeAt fetch 0x60066758 = none ∧
  stackAt fetch 0x60066758 = some ⟨true, 10, 72⟩ ∧ CopyBlock.Call fetch 0x6006675a ∧
  fetchInst fetch 0x60066766 = some (.immediate 18 9 0) ∧
  WotsIndex.StoreCall fetch 0x6006676a 0 732 0xfffffcd2 ∧
  WotsIndex.StoreCall fetch 0x6006677a 0 733 0xfffffcc2 ∧
  WotsIndex.StoreCall fetch 0x6006678a 0 734 0xfffffcb2 ∧
  WotsIndex.StoreCall fetch 0x6006679a 19 735 0xfffffca2 ∧
  fetchInst fetch 0x600667aa = none ∧ storeAt fetch 0x600667aa = none ∧
  stackAt fetch 0x600667aa = some ⟨false, 22, 12⟩ ∧
  fetchInst fetch 0x600667ac = some (.alu .add 26 24 22)

instance (f) : Decidable (Code f) := by unfold Code WotsIndex.StoreCall; infer_instance

private theorem storeCall {fetch p src off lower} (code : WotsIndex.StoreCall fetch p src off lower)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (live : Frame.Regs) (data : RV32Memory.Bytes)
    (write : Frame.sampleRam (live 18 + off) = true) :
    RV32Memory.run fetch Frame.sampleRam 9 ⟨⟨p, live⟩, data⟩ =
      some ⟨⟨p + 4 + 12, Wipe.called live (p + 4 + 12)⟩,
        put data (live 18 + off) ((State.mk p live).read src).toUInt8⟩ := by
  rw [store_next _ code.1 code.2.1 (by exact write)]
  exact lift_run (BoxCall.call runtime code.2.2 live) Frame.sampleRam _

def tagged (data : RV32Memory.Bytes) (index : UInt32) :=
  WotsIndex.written (RV32Word.store data (top + 72) 15) index

theorem tagWord (data : RV32Memory.Bytes) (index off : UInt32)
    (high : ∀ i : Fin 4, Wipe.limit ≤ top + off + i.val.toUInt32) :
    RV32Word.load (tagged data index) (top + off) =
      RV32Word.load (RV32Word.store data (top + 72) 15) (top + off) := by
  apply RV32Word.load_congr
  · apply WotsIndex.above
    simpa only [show (0 : Fin 4).val.toUInt32 = 0 from rfl, UInt32.add_zero] using high 0
  all_goals first | exact WotsIndex.above _ _ _ (high 1) | exact WotsIndex.above _ _ _ (high 2)
                  | exact WotsIndex.above _ _ _ (high 3)

def registers (live : Frame.Regs) (r : Reg) :=
  if r = 26 then live 24 + 3266 else if r = 22 then 3266 else if r = 18 then Wipe.base
  else Wipe.called live 0x600667aa r


attribute [-instance] instLawfulBCmpCompare_mathlib in
theorem machineRun {fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (live : Frame.Regs) (data : RV32Memory.Bytes) (sp : live 2 = top) (base : live 9 = Wipe.base)
    (mode : RV32Word.load data (top + 16) = 0) (anchor : RV32Word.load data (top + 12) = 3266) :
    RV32Memory.run fetch Frame.sampleRam 52 ⟨⟨0x60066726, live⟩, data⟩ =
      some ⟨⟨0x600667b0, registers live⟩, tagged data (live 19)⟩ := by
  obtain ⟨nr, ns, lw, branch, li, jump, nr', ns', sw, box, mv, a, b, c, d, nr'', ns'', lw', add⟩ := code
  have reload : RV32Word.load (tagged data (live 19)) (top + 12) = 3266 := by
    rw [tagWord _ _ _ (by decide +kernel), XorFrame.load_other _ _ _ _ _ (by decide +kernel), anchor]
  rw [stack_next _ nr ns lw (by change wordAllowed Frame.sampleRam (live 2 + 16) = true; rw [sp]; decide),
    reg_next _ branch]
  simp [stackExec, StackOp.address, execute, State.read, State.write, sp, mode]
  rw [reg_next _ li, reg_next _ jump, stack_next _ nr' ns' sw (by
    change wordAllowed Frame.sampleRam (live 2 + 72) = true; rw [sp]; decide)]
  simp [stackExec, StackOp.address, execute, State.read, State.write, sp]
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime box _) Frame.sampleRam _) 39, reg_next _ mv]
  simp [execute, State.read, State.write, Wipe.called, base]
  rw [RV32Memory.run_append (storeCall a runtime _ _ (by change Frame.sampleRam (Wipe.base + 732) = true; decide)) 29]
  simp only [UInt32.reduceAdd]
  rw [RV32Memory.run_append (storeCall b runtime _ _ (by change Frame.sampleRam (Wipe.base + 733) = true; decide)) 20]
  simp only [UInt32.reduceAdd]
  rw [RV32Memory.run_append (storeCall c runtime _ _ (by change Frame.sampleRam (Wipe.base + 734) = true; decide)) 11]
  simp only [UInt32.reduceAdd]
  rw [RV32Memory.run_append (storeCall d runtime _ _ (by change Frame.sampleRam (Wipe.base + 735) = true; decide)) 2]
  simp only [UInt32.reduceAdd]
  rw [stack_next _ nr'' ns'' lw' (by change wordAllowed Frame.sampleRam (live 2 + 12) = true; rw [sp]; decide),
    reg_next _ add]
  simp [RV32Memory.run, stackExec, StackOp.address, execute, Op.eval, State.read, State.write, Wipe.called, sp,
    tagged, WotsIndex.written] at reload ⊢
  rw [reload]
  funext r
  by_cases h26 : r = 26
  · subst r; rfl
  by_cases h22 : r = 22
  · subst r; rfl
  by_cases h18 : r = 18
  · subst r; rfl
  by_cases h10 : r = 10
  · subst r; rfl
  by_cases h11 : r = 11
  · subst r; rfl
  by_cases h1 : r = 1
  · subst r; rfl
  simp [registers, Wipe.called, *]

def afterLoad (index : UInt32) (buf : Buf) :=
  let value := chainF wotsRegion (by decide) buf 0 15
  wotsChains (copy value 740 (slot index) 18) false (index + 1)

structure Ready (regs : Frame.Regs) (input : Buf) (origin : Machine) (index : UInt32) (s : Machine) : Prop where
  pc : s.cpu.pc = 0x600667b0
  first : 1 ≤ index
  active : index < 36
  stack : s.cpu.regs 2 = top
  base9 : s.cpu.regs 9 = Wipe.base
  base18 : s.cpu.regs 18 = Wipe.base
  current : s.cpu.regs 19 = index
  anchorReg : s.cpu.regs 22 = 3266
  pointer : s.cpu.regs 24 = Wipe.base + delta index
  offset : s.cpu.regs 25 = delta index
  address : s.cpu.regs 26 = Wipe.base + slot index + 8
  firstByte : s.cpu.regs 26 - 8 = Wipe.base + slot index
  anchor : RV32Word.load s.data (top + 12) = 3266
  mode : RV32Word.load s.data (top + 16) = 0
  stop : RV32Word.load s.data (top + 72) = 15
  rep : Frame.Represents s.data (LaneResume.snapshot s.data)
  source : afterLoad index (copyLoop (LaneResume.snapshot s.data) (slot index) 740 18 0) = wotsChains input false 0
  origin : Origin regs input origin s.data

theorem layout (index : UInt32) (active : index < 36) :
    Wipe.base + delta index + 3266 = Wipe.base + slot index + 8 ∧
    (slot index ≤ 65536 && (18 : UInt32) ≤ 65536 - slot index) = true := by
  let i : Fin 36 := ⟨index.toNat, active⟩
  rw [show index = i.val.toUInt32 from UInt32.ofNat_toNat.symm]
  exact (by decide +kernel : ∀ i : Fin 36,
    Wipe.base + delta i.val.toUInt32 + 3266 = Wipe.base + slot i.val.toUInt32 + 8 ∧
    (slot i.val.toUInt32 ≤ 65536 && (18 : UInt32) ≤ 65536 - slot i.val.toUInt32) = true) i

theorem advance {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {regs input origin index mid} (head : Head regs input origin index mid) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam 52 mid = some final ∧ Ready regs input origin index final := by
  let live := registers mid.cpu.regs
  have run := machineRun code runtime mid.cpu.regs mid.data head.stack head.base head.mode head.anchor
  rw [← head.pc, head.current] at run
  have addr : live 26 = Wipe.base + delta index + 3266 := congrArg (· + 3266) head.pointer
  obtain ⟨address, fits⟩ := layout index head.active
  have rep : Frame.Represents (RV32Word.store mid.data (top + 72) 15) (LaneResume.snapshot mid.data) := by
    intro pos bound
    rw [RV32Word.store_other, head.rep pos bound]
    all_goals exact UInt32.ne_of_lt (UInt32.lt_of_lt_of_le (Frame.arena_bound pos bound) (by decide))
  have written : Frame.Represents (tagged mid.data index) (put32 (LaneResume.snapshot mid.data) 732 index) := WotsIndex.represents rep index head.active
  have src := head.source
  rw [wotsChains, dite_eq_left head.active] at src
  have copying : ∀ buf, copy buf (slot index) 740 18 = copyLoop buf (slot index) 740 18 0 := by
    intro buf
    obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp fits
    simp [copy, lo, hi]
  change afterLoad index (copy (put32 (LaneResume.snapshot mid.data) 732 index) (slot index) 740 18) =
    wotsChains input false 0 at src
  rw [copying] at src
  refine ⟨_, run, ⟨rfl, head.first, head.active, head.stack, head.base, rfl, head.current, rfl,
    head.pointer, head.offset, addr.trans address, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · change live 26 - 8 = _
    rw [addr, address, UInt32.add_sub_cancel]
  · change RV32Word.load (tagged mid.data index) (top + 12) = _
    rw [tagWord _ _ _ (by decide +kernel), XorFrame.load_other _ _ _ _ _ (by decide +kernel), head.anchor]
  · change RV32Word.load (tagged mid.data index) (top + 16) = _
    rw [tagWord _ _ _ (by decide +kernel), XorFrame.load_other _ _ _ _ _ (by decide +kernel), head.mode]
  · exact (tagWord _ _ 72 (by decide +kernel)).trans (RV32Word.load_store _ _ _)
  · change Frame.Represents (tagged mid.data index) (LaneResume.snapshot (tagged mid.data index))
    rw [LaneResume.recover written]; exact written
  · change afterLoad index (copyLoop (LaneResume.snapshot (tagged mid.data index)) _ _ _ _) = _
    rw [LaneResume.recover written]; exact src
  · obtain ⟨prior, entry, high⟩ := head.origin
    refine ⟨prior, entry, fun a h => ?_⟩
    change WotsIndex.written _ index a = _
    rw [WotsIndex.above _ _ _ (UInt32.le_trans (by decide) h), RV32Word.store_other, high a h]
    all_goals exact Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le (by decide) h))

#print axioms LeanKey.Machine.WotsNext.machineRun
#print axioms LeanKey.Machine.WotsNext.layout
#print axioms LeanKey.Machine.WotsNext.tagWord
end LeanKey.Machine.WotsNext

#print axioms LeanKey.Machine.WotsNext.SetupCode
#print axioms LeanKey.Machine.WotsNext.Code
#print axioms LeanKey.Machine.WotsNext.setup
#print axioms LeanKey.Machine.WotsNext.advance
