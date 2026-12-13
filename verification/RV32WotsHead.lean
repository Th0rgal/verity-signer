import verification.RV32WotsEntry
import verification.RV32WotsIndex

set_option autoImplicit false

namespace LeanKey.Machine.WotsHead

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x6006619e = some (.alu .add 10 18 9) ∧
  fetchInst fetch 0x600661a2 = some (.immediate 10 10 2047) ∧
  fetchInst fetch 0x600661a6 = none ∧ storeAt fetch 0x600661a6 = none ∧
  stackAt fetch 0x600661a6 = some ⟨true, 10, 60⟩ ∧
  fetchInst fetch 0x600661a8 = none ∧ storeAt fetch 0x600661a8 = none ∧
  stackAt fetch 0x600661a8 = none ∧ loadAt fetch 0x600661a8 = some ⟨10, 8, 1193⟩ ∧
  BoxCall.Code fetch 0x600661ac 0xffffc000 0x294 ∧
  fetchInst fetch 0x600661b8 = none ∧ storeAt fetch 0x600661b8 = some ⟨18, 8, 740⟩

instance (fetch : Fetch) : Decidable (Code fetch) := by unfold Code; infer_instance

def pointer (live : Frame.Regs) := live 18 + live 9 + 2047

def spill (live : Frame.Regs) (data : RV32Memory.Bytes) := RV32Word.store data (live 2 + 60) (pointer live)

def registers (live : Frame.Regs) (byte : UInt8) (reg : Reg) :=
  if reg = 8 then byte.toUInt32 else Wipe.called live 0x600661b8 reg

theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (live : Frame.Regs) (data : RV32Memory.Bytes)
    (slot : wordAllowed allowed (live 2 + 60) = true) (read : allowed (pointer live + 1193) = true)
    (write : allowed (live 18 + 740) = true) :
    let byte := spill live data (pointer live + 1193)
    RV32Memory.run fetch allowed 13 ⟨⟨0x6006619e, live⟩, data⟩ =
      some ⟨⟨0x600661bc, registers live byte⟩, put (spill live data) (live 18 + 740) byte⟩ := by
  obtain ⟨add, off, nr, ns, sw, nr', ns', nt, lb, call, nr'', sb⟩ := code
  rw [reg_next _ add, reg_next _ off, stack_next _ nr ns sw (by exact slot),
    load_next _ nr' ns' nt lb (by exact read)]
  change RV32Memory.run fetch allowed (8 + 1) ⟨⟨0x600661ac, _⟩, _⟩ = _
  rw [RV32Memory.run_append (lift_run (BoxCall.call runtime call _) allowed _) 1,
    store_next _ nr'' sb (by exact write)]
  simp [RV32Memory.run, stackExec, StackOp.address, execute, Op.eval, RV32Memory.write,
    Store.address, Load.address, State.read, State.write, Wipe.called, spill, pointer]
  funext reg
  by_cases zero : reg = 0
  · subst reg; rfl
  by_cases tmp : reg = 8
  · subst reg; rfl
  by_cases a0 : reg = 10
  · subst reg; rfl
  by_cases a1 : reg = 11
  · subst reg; rfl
  by_cases ra : reg = 1
  · subst reg; rfl
  simp [registers, Wipe.called, *]

def SaveCode (fetch : Fetch) : Prop :=
  fetchInst fetch 0x600661bc = none ∧ storeAt fetch 0x600661bc = none ∧
  stackAt fetch 0x600661bc = some ⟨true, 19, 28⟩ ∧
  fetchInst fetch 0x600661be = some (.compact .add 9 9 19)

instance (fetch : Fetch) : Decidable (SaveCode fetch) := by unfold SaveCode; infer_instance

theorem save {fetch : Fetch} (code : SaveCode fetch) (allowed : Writable) (live : Frame.Regs)
    (data : RV32Memory.Bytes) (slot : wordAllowed allowed (live 2 + 28) = true) :
    RV32Memory.run fetch allowed 2 ⟨⟨0x600661bc, live⟩, data⟩ = some
      ⟨⟨0x600661c0, fun reg => if reg = 9 then live 9 + live 19 else live reg⟩,
        RV32Word.store data (live 2 + 28) (live 19)⟩ := by
  obtain ⟨nr, ns, sw, add⟩ := code
  rw [stack_next _ nr ns sw (by exact slot), reg_next _ add]
  simp [RV32Memory.run, stackExec, StackOp.address, execute, Op.eval, State.read, State.write]
  funext reg
  by_cases same : reg = 9 <;> simp [*]

def tagged (input : Buf) := put32 input 732 0

def first (input : Buf) := store (tagged input) 740 (load (tagged input) 3240)

def afterLoad (buf : Buf) :=
  let value := chainF wotsRegion (by decide) buf 0 15
  wotsChains (copy value 740 3240 18) false 1

def Ready (regs : Frame.Regs) (input : Buf) (origin : Machine) (final : Machine) :=
  final.cpu.pc = 0x600661c0 ∧ final.cpu.regs 2 = 0x611fff00 ∧ final.cpu.regs 9 = 3266 ∧
  final.cpu.regs 18 = Wipe.base ∧ final.cpu.regs 20 = 0 ∧ Frame.Represents final.data (first input) ∧
  afterLoad (copyLoop (LaneResume.snapshot final.data) 3240 740 18 1) = wotsChains input false 0 ∧
  RV32Word.load final.data (0x611fff00 + 28) = 3266 ∧
  RV32Word.load final.data (0x611fff00 + 60) = Wipe.base + 2047 ∧
  RV32Word.load final.data (0x611fff00 + 16) = 0 ∧
  ∃ prior, WotsEntry.Ready regs input origin prior ∧
    ∀ addr, 0x611fff48 ≤ addr → final.data addr = prior.data addr

theorem stackStore {data : RV32Memory.Bytes} {input : Buf} (rep : Frame.Represents data input)
    (slot value : UInt32) (fits : slot ≤ 68) :
    Frame.Represents (RV32Word.store data (0x611fff00 + slot) value) input := by
  intro pos inside
  have different (delta : UInt32) (small : delta < 4) : Wipe.base + UInt32.ofNat pos ≠ 0x611fff00 + slot + delta := by
    apply UInt32.ne_of_lt
    apply UInt32.lt_of_lt_of_le (Frame.arena_bound pos inside)
    change slot.toNat ≤ 68 at fits
    change delta.toNat < 4 at small
    simp only [Wipe.limit, UInt32.le_iff_toNat_le, UInt32.toNat_add, UInt32.reduceToNat]
    omega
  rw [RV32Word.store_other, rep pos inside]
  · simpa only [UInt32.add_zero] using different 0 (by decide)
  all_goals exact different _ (by decide)

theorem advance {fetch : Fetch} (tag : WotsIndex.Code fetch) (code : Code fetch) (setup : SaveCode fetch)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) {regs : Frame.Regs} {origin : Machine} {mid : Machine} {input : Buf}
    (ready : WotsEntry.Ready regs input origin mid) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam 57 mid = some final ∧ Ready regs input origin final := by
  have witness := ready
  obtain ⟨pc, top, _, idx, mode, _, rep, _⟩ := ready
  obtain ⟨prior, enter, here, slot, count, base, stack, index, current, intact⟩ :=
    WotsIndex.refines tag runtime _ Frame.stack_witness.2.2.1 mid.cpu.regs mid.data _ rep (by rw [idx]; decide)
  rw [← pc] at enter
  rw [idx] at slot index current
  rw [top] at stack
  have addr : pointer prior.cpu.regs + 1193 = Wipe.base + 3240 := by rw [pointer, base, slot]; rfl
  have step := run code runtime Frame.sampleRam prior.cpu.regs prior.data (by rw [stack]; decide)
    (by rw [addr]; decide) (by rw [base]; decide)
  have spilled : Frame.Represents (spill prior.cpu.regs prior.data) (tagged input) := by
    rw [spill, stack]; exact stackStore current _ _ (by decide)
  have byte : spill prior.cpu.regs prior.data (pointer prior.cpu.regs + 1193) = load (tagged input) 3240 := by
    rw [addr, _root_.Spec.Fast.load_at _ _ (by decide)]
    exact spilled 3240 (by decide)
  dsimp only at step
  rw [← here, byte, base] at step
  have loaded := (RV32Memory.run_append enter 13).trans step
  let last := registers prior.cpu.regs (load (tagged input) 3240)
  have next := save setup Frame.sampleRam last (put (spill prior.cpu.regs prior.data)
    (Wipe.base + 740) (load (tagged input) 3240)) (by change wordAllowed _ (prior.cpu.regs 2 + 28) = true; rw [stack]; decide)
  have saved : last 2 = 0x611fff00 := stack
  have represented := stackStore (Frame.store_byte spilled 740 (load (tagged input) 3240) (by decide)) 28 (last 19) (by decide)
  rw [saved] at next
  refine ⟨_, (RV32Memory.run_append loaded 2).trans next, rfl, stack, ?_, base, index, represented, ?_, ?_, ?_, ?_, mid, witness, ?_⟩
  · change prior.cpu.regs 9 + prior.cpu.regs 19 = _; rw [slot, count]; rfl
  · have source : wotsChains input false 0 = wotsChains input false 0 := rfl
    conv at source => lhs; rw [wotsChains, dite_eq_left (by decide)]
    rw [LaneResume.recover represented]
    simp only [Bool.false_eq_true, ↓reduceIte, UInt32.mul_zero, UInt32.add_zero, UInt32.zero_add] at source
    have start (buf : Buf) : copy buf 3240 740 18 = copyLoop (store buf 740 (load buf 3240)) 3240 740 18 1 := by
      rw [copy, ite_eq_left (by decide), copyLoop, dite_eq_left (by decide)]; rfl
    rw [start] at source
    exact source
  · rw [RV32Word.load_store]; exact count
  · rw [XorFrame.load_other _ _ _ _ _ (by decide +kernel)]
    have same : ∀ data byte, RV32Word.load (put data (Wipe.base + 740) byte) (0x611fff00 + 60) =
        RV32Word.load data (0x611fff00 + 60) := by
      intro data byte; apply RV32Word.load_congr <;> simp [RV32Memory.put, Wipe.base]
    rw [same, spill, stack, RV32Word.load_store, pointer, base, slot]; rfl
  · rw [XorFrame.load_other _ _ _ _ _ (by decide +kernel)]
    have same : ∀ data byte, RV32Word.load (put data (Wipe.base + 740) byte) (0x611fff00 + 16) =
        RV32Word.load data (0x611fff00 + 16) := by
      intro data byte; apply RV32Word.load_congr <;> simp [RV32Memory.put, Wipe.base]
    rw [same, spill, stack, XorFrame.load_other _ _ _ _ _ (by decide +kernel), ← mode]
    apply RV32Word.load_congr <;> apply intact <;> decide
  · intro addr high
    change RV32Word.store (put (spill prior.cpu.regs prior.data) _ _) _ _ addr = _
    simp (disch := (exact Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le (by decide) high)))) only
      [spill, stack, UInt32.reduceAdd, RV32Word.store_other, RV32Memory.put, Wipe.base]
    rw [ite_eq_right (Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le (by decide) high)))]
    exact intact addr (UInt32.le_trans (by decide) high)

end LeanKey.Machine.WotsHead

#print axioms LeanKey.Machine.WotsHead.run
#print axioms LeanKey.Machine.WotsHead.save
#print axioms LeanKey.Machine.WotsHead.stackStore
#print axioms LeanKey.Machine.WotsHead.advance
