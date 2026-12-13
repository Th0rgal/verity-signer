import verification.RV32WotsNext
import verification.RV32WotsGuardHeadCall

set_option autoImplicit false

namespace LeanKey.Machine.WotsGuardHead

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast WotsNext

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x600667b0 = none ∧ storeAt fetch 0x600667b0 = none ∧ stackAt fetch 0x600667b0 = none ∧
  loadAt fetch 0x600667b0 = some ⟨26, 8, 0xfffffff8⟩ ∧ CopyBlock.Call fetch 0x600667b4 ∧
  fetchInst fetch 0x600667c0 = some (.li 9 0) ∧ fetchInst fetch 0x600667c2 = some (.compact .add 22 22 25) ∧
  fetchInst fetch 0x600667c4 = some (.immediate 10 22 0xfffffff9) ∧ fetchInst fetch 0x600667c8 = some (.cshift false 10 16) ∧
  fetchInst fetch 0x600667ca = none ∧ storeAt fetch 0x600667ca = some ⟨18, 8, 740⟩ ∧
  fetchInst fetch 0x600667ce = none ∧ storeAt fetch 0x600667ce = none ∧
  stackAt fetch 0x600667ce = some ⟨true, 10, 68⟩ ∧
  fetchInst fetch 0x600667d0 = some (.equality true false 10 0 16) ∧
  ShortCode fetch 0x600667d2 0xffffc000 0xfffffc70 ∧
  fetchInst fetch 0x600667dc = none ∧ storeAt fetch 0x600667dc = none ∧ stackAt fetch 0x600667dc = none ∧
  loadAt fetch 0x600667dc = some ⟨26, 9, 0xfffffff9⟩

instance (f) : Decidable (Code f) := by unfold Code; infer_instance

def saved (data : RV32Memory.Bytes) (byte : UInt8) :=
  RV32Word.store (put data (Wipe.base + 740) byte) (top + 68) 0

def registers (live : Frame.Regs) (index : UInt32) (a b : UInt8) (r : Reg) :=
  if r = 9 then b.toUInt32 else if r = 8 then a.toUInt32 else if r = 22 then slot index + 8
  else Wipe.called live 0x600667dc r

private theorem layout (index : UInt32) (active : index < 36) :
    let src := slot index
    3266 + delta index = src + 8 ∧ ((src + 8 + 0xfffffff9) >>> 16) = 0 ∧
    Wipe.base + src + 8 + 0xfffffff8 = Wipe.base + src ∧
    Wipe.base + src + 8 + 0xfffffff9 = Wipe.base + (src + 1) ∧
    src.toNat < arena ∧ (src + 1).toNat < arena ∧
    Frame.sampleRam (Wipe.base + src) = true ∧ Frame.sampleRam (Wipe.base + (src + 1)) = true ∧
    Wipe.base + (src + 1) ≠ Wipe.base + 740 := by
  let i : Fin 36 := ⟨index.toNat, active⟩
  rw [show index = i.val.toUInt32 from UInt32.ofNat_toNat.symm]
  generalize i = j
  revert j
  decide +kernel

private def loaded (live : Frame.Regs) (a : UInt8) (r : Reg) :=
  if r = 8 then a.toUInt32 else live r

private def adjusted (live : Frame.Regs) (index : UInt32) (r : Reg) :=
  if r = 10 then 0 else if r = 22 then slot index + 8 else if r = 9 then 0 else live r

private theorem adjust {fetch live index} (li : fetchInst fetch 0x600667c0 = some (.li 9 0))
    (add : fetchInst fetch 0x600667c2 = some (.compact .add 22 22 25))
    (sub : fetchInst fetch 0x600667c4 = some (.immediate 10 22 0xfffffff9))
    (shift : fetchInst fetch 0x600667c8 = some (.cshift false 10 16))
    (sum : live 22 + live 25 = slot index + 8)
    (zero : ((slot index + 8 + 0xfffffff9) >>> 16) = 0) :
    RV32Leaf.run fetch 4 ⟨0x600667c0, live⟩ = some ⟨0x600667ca, adjusted live index⟩ := by
  rw [run_next li, run_next add, run_next sub, run_next shift]
  simp [RV32Leaf.run, execute, Op.eval, State.read, State.write, sum, zero]
  funext r
  by_cases a : r = 10 <;> by_cases b : r = 22 <;> by_cases c : r = 9 <;> simp [adjusted, *]

private theorem spill {fetch live} (nr : fetchInst fetch 0x600667ca = none)
    (sb : storeAt fetch 0x600667ca = some ⟨18, 8, 740⟩)
    (nr' : fetchInst fetch 0x600667ce = none) (ns : storeAt fetch 0x600667ce = none)
    (sw : stackAt fetch 0x600667ce = some ⟨true, 10, 68⟩)
    (branch : fetchInst fetch 0x600667d0 = some (.equality true false 10 0 16))
    (sp : live 2 = top) (base : live 18 = Wipe.base) (zero : live 10 = 0)
    (data : RV32Memory.Bytes) (a : UInt8) (byte : live 8 = a.toUInt32) :
    RV32Memory.run fetch Frame.sampleRam 3 ⟨⟨0x600667ca, live⟩, data⟩ =
      some ⟨⟨0x600667d2, live⟩, saved data a⟩ := by
  rw [store_next _ nr sb (by change Frame.sampleRam (live 18 + 740) = true; rw [base]; decide),
    stack_next _ nr' ns sw (by change wordAllowed Frame.sampleRam (live 2 + 68) = true; rw [sp]; decide),
    reg_next _ branch]
  simp [RV32Memory.run, execute, RV32Memory.write, Store.address, State.read, stackExec, StackOp.address,
    sp, base, zero, byte, saved]

theorem machineRun {fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {regs input origin index mid} (ready : WotsNext.Ready regs input origin index mid) :
    let buf := LaneResume.snapshot mid.data
    let a := load buf (slot index)
    let b := load buf (slot index + 1)
    RV32Memory.run fetch Frame.sampleRam 24 mid = some ⟨⟨0x600667e0, registers mid.cpu.regs index a b⟩, saved mid.data a⟩ := by
  obtain ⟨nr, ns, nt, lb, box, li, add, sub, shift, nr', sb, nr'', ns'', sw, branch, short, nr3, ns3, nt3, lb'⟩ := code
  obtain ⟨sum, zero, addr0, addr1, fit0, fit1, perm0, perm1, apart⟩ := layout index ready.active
  have byte0 := ready.rep _ fit0
  have byte1 := ready.rep _ fit1
  rw [UInt32.ofNat_toNat, ← _root_.Spec.Fast.load_at _ _ fit0] at byte0
  rw [UInt32.ofNat_toNat, ← _root_.Spec.Fast.load_at _ _ fit1] at byte1
  have below := Frame.arena_bound _ fit1
  rw [UInt32.ofNat_toNat] at below
  let a := load (LaneResume.snapshot mid.data) (slot index)
  have read1 : saved mid.data a (Wipe.base + (slot index + 1)) = load (LaneResume.snapshot mid.data) (slot index + 1) := by
    rw [saved, RV32Word.store_other, RV32Memory.put, ite_eq_right apart, byte1]
    all_goals exact UInt32.ne_of_lt (UInt32.lt_of_lt_of_le below (by decide))
  let l := loaded mid.cpu.regs a
  let c := Wipe.called l 0x600667c0
  let d := adjusted c index
  let e := Wipe.called d 0x600667dc
  have first : RV32Memory.run fetch Frame.sampleRam 1 mid = some ⟨⟨0x600667b4, l⟩, mid.data⟩ := by
    rw [show mid = ⟨⟨0x600667b0, mid.cpu.regs⟩, mid.data⟩ from by rw [← ready.pc]]
    rw [load_next _ nr ns nt lb (by simpa [Load.address, State.read, ready.address, addr0] using perm0)]
    simp [RV32Memory.run, readByte, Load.address, State.read, State.write, ready.address, addr0, byte0]
    funext r
    by_cases h : r = 8 <;> simp [l, loaded, a, h]
  have called := lift_run (BoxCall.call runtime box l) Frame.sampleRam mid.data
  have adjustedRun := lift_run (adjust li add sub shift (live := c) (by
    change mid.cpu.regs 22 + mid.cpu.regs 25 = _; rw [ready.anchorReg, ready.offset, sum]) zero)
    Frame.sampleRam mid.data
  have stored := spill nr' sb nr'' ns'' sw branch (live := d) ready.stack ready.base18 rfl mid.data a rfl
  have call := lift_run (shortCall runtime short d rfl) Frame.sampleRam (saved mid.data a)
  have last : RV32Memory.run fetch Frame.sampleRam 1 ⟨⟨0x600667dc, e⟩, saved mid.data a⟩ =
      some ⟨⟨0x600667e0, registers mid.cpu.regs index a (load (LaneResume.snapshot mid.data) (slot index + 1))⟩,
        saved mid.data a⟩ := by
    have ptr : e 26 = Wipe.base + slot index + 8 := ready.address
    rw [load_next _ nr3 ns3 nt3 lb' (by simpa [Load.address, State.read, ptr, addr1] using perm1)]
    simp [RV32Memory.run, readByte, Load.address, State.read, State.write, ptr, addr1, read1]
    funext r
    by_cases h9 : r = 9
    · subst r; rfl
    by_cases h8 : r = 8
    · subst r; rfl
    by_cases h22 : r = 22
    · subst r; rfl
    simp (config := {contextual := true}) [registers, e, d, adjusted, c, Wipe.called, l, loaded, h9, h8, h22]
  have pair := (RV32Memory.run_append first 8).trans called
  have through := (RV32Memory.run_append pair 4).trans adjustedRun
  have memory := (RV32Memory.run_append through 3).trans stored
  exact (RV32Memory.run_append ((RV32Memory.run_append memory 7).trans call) 1).trans last

theorem sameAbove (data : RV32Memory.Bytes) (byte : UInt8) (addr : UInt32) (high : Wipe.limit ≤ addr)
    (apart : addr < top + 68 ∨ top + 72 ≤ addr) : saved data byte addr = data addr := by
  rw [saved, RV32Word.store_other, RV32Memory.put,
    ite_eq_right (Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le (by decide) high)))]
  all_goals rcases apart with lo | hi
  all_goals first
    | exact UInt32.ne_of_lt (UInt32.lt_of_lt_of_le lo (by decide))
    | exact Ne.symm (UInt32.ne_of_lt (UInt32.lt_of_lt_of_le (by decide) hi))

structure Ready (regs : Frame.Regs) (input : Buf) (origin : Machine) (index : UInt32) (s : Machine) : Prop where
  pc : s.cpu.pc = 0x600667e0
  first : 1 ≤ index
  active : index < 36
  stack : s.cpu.regs 2 = top
  base : s.cpu.regs 18 = Wipe.base
  current : s.cpu.regs 19 = index
  offset : s.cpu.regs 22 = slot index + 8
  pointer : s.cpu.regs 24 = Wipe.base + delta index
  stride : s.cpu.regs 25 = delta index
  address : s.cpu.regs 26 = Wipe.base + slot index + 8
  byte1 : s.cpu.regs 9 = (load (LaneResume.snapshot s.data) (slot index + 1)).toUInt32
  guard : RV32Word.load s.data (top + 68) = 0
  anchor : RV32Word.load s.data (top + 12) = 3266
  mode : RV32Word.load s.data (top + 16) = 0
  stop : RV32Word.load s.data (top + 72) = 15
  rep : Frame.Represents s.data (LaneResume.snapshot s.data)
  source : afterLoad index (copyLoop (LaneResume.snapshot s.data) (slot index) 740 18 1) = wotsChains input false 0
  origin : Origin regs input origin s.data

theorem advance {fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {regs input origin index mid} (ready : WotsNext.Ready regs input origin index mid) :
    ∃ final, RV32Memory.run fetch Frame.sampleRam 24 mid = some final ∧ Ready regs input origin index final ∧
      ∀ addr, Wipe.limit ≤ addr → (addr < top + 68 ∨ top + 72 ≤ addr) → final.data addr = mid.data addr := by
  let buf := LaneResume.snapshot mid.data
  let a := load buf (slot index)
  let mem := saved mid.data a
  let next := store buf 740 a
  have rep : Frame.Represents mem next := WotsHead.stackStore
    (Frame.store_byte ready.rep 740 a (by decide)) 68 0 (by decide)
  have snap : LaneResume.snapshot mem = next := LaneResume.recover rep
  obtain ⟨_, _, _, _, _, fit, _, _, apart⟩ := layout index ready.active
  have old := ready.rep _ fit
  have new := rep _ fit
  rw [UInt32.ofNat_toNat, ← _root_.Spec.Fast.load_at _ _ fit] at old new
  have below := Frame.arena_bound _ fit
  rw [UInt32.ofNat_toNat] at below
  have byte : load next (slot index + 1) = load buf (slot index + 1) := by
    rw [← new]
    unfold mem saved
    rw [RV32Word.store_other, RV32Memory.put, ite_eq_right apart, old]
    all_goals exact UInt32.ne_of_lt (UInt32.lt_of_lt_of_le below (by decide))
  have slotKept (off : UInt32) (safe : ∀ i : Fin 4, let addr := top + off + i.val.toUInt32
      Wipe.limit ≤ addr ∧ (addr < top + 68 ∨ top + 72 ≤ addr)) :
      RV32Word.load mem (top + off) = RV32Word.load mid.data (top + off) := by
    have eq (i : Fin 4) := sameAbove mid.data a _ (safe i).1 (safe i).2
    apply RV32Word.load_congr
    · simpa only [show (0 : Fin 4).val.toUInt32 = 0 from rfl, UInt32.add_zero] using eq 0
    all_goals first | exact eq 1 | exact eq 2 | exact eq 3
  have src := ready.source
  rw [copyLoop, dite_eq_left (by decide)] at src
  refine ⟨_, machineRun code runtime ready, ⟨rfl, ready.first, ready.active, ready.stack, ready.base18,
    ready.current, rfl, ready.pointer, ready.offset, ready.address, ?_, RV32Word.load_store _ _ _,
    (slotKept 12 (by decide +kernel)).trans ready.anchor, (slotKept 16 (by decide +kernel)).trans ready.mode,
    (slotKept 72 (by decide +kernel)).trans ready.stop, ?_, ?_, ?_⟩, sameAbove mid.data a⟩
  · change (load buf (slot index + 1)).toUInt32 = (load (LaneResume.snapshot mem) _).toUInt32
    rw [snap, byte]
  · change Frame.Represents mem (LaneResume.snapshot mem)
    rw [snap]; exact rep
  · change afterLoad index (copyLoop (LaneResume.snapshot mem) _ _ _ _) = _
    rw [snap]; simpa only [next, a, buf, UInt32.add_zero, UInt32.reduceAdd] using src
  · obtain ⟨prior, entry, high⟩ := ready.origin
    exact ⟨prior, entry, fun addr h =>
      (sameAbove mid.data a addr (UInt32.le_trans (by decide) h)
        (Or.inr (UInt32.le_trans (by decide) h))).trans (high addr h)⟩

end LeanKey.Machine.WotsGuardHead

#print axioms LeanKey.Machine.WotsGuardHead.Code
#print axioms LeanKey.Machine.WotsGuardHead.machineRun
#print axioms LeanKey.Machine.WotsGuardHead.sameAbove
#print axioms LeanKey.Machine.WotsGuardHead.advance
