import verification.RV32FullBounds

set_option autoImplicit false

namespace LeanKey.Machine.FullFirst

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory LeanKey.Fast FullEntry


def Spill (fetch : Fetch) (pc slot : UInt32) : Prop :=
  fetchInst fetch pc = none ∧ storeAt fetch pc = none ∧ stackAt fetch pc = some ⟨true, 10, slot⟩

def Gate (fetch : Fetch) (pc target : UInt32) (tmp : Reg) (disp : UInt32) : Prop :=
  fetchInst fetch pc = some (.compact .add 8 0 tmp) ∧
  fetchInst fetch (pc + 2) = some (.immediate 10 23 disp) ∧
  fetchInst fetch (pc + 6) = some (.branch true 10 22 (target - (pc + 6)))

def Code (fetch : Fetch) : Prop :=
  fetchInst fetch 0x60064ad4 = some (.branch false 10 22 0x1cc) ∧
  FullLoad.Code fetch 0 ∧ Spill fetch 0x60064afc 72 ∧ Gate fetch 0x60064afe 0x60064caa 24 9 ∧
  FullLoad.Code fetch 1 ∧ Spill fetch 0x60064cce 68 ∧ Gate fetch 0x60064cd0 0x60064b12 9 10 ∧
  FullLoad.Code fetch 2 ∧ Spill fetch 0x60064b36 64 ∧
  fetchInst fetch 0x60064b38 = none ∧ storeAt fetch 0x60064b38 = none ∧
  stackAt fetch 0x60064b38 = some ⟨false, 22, 120⟩ ∧ Gate fetch 0x60064b3a 0x60064ce4 24 11

instance (fetch) : Decidable (Code fetch) := by unfold Code Spill Gate; infer_instance

structure Live (block : Fin 5) (lane : UInt32) (live : Frame.Regs) : Prop where
  stack : live 2 = top
  zero : live 8 = 0
  test : live 10 = FullEntry.position block lane + 8
  ptr : live 18 = Wipe.base + (LeafFinal.src.off + FullEntry.position block lane)
  src : live 21 = LeafFinal.src.off + FullEntry.position block lane
  len : live 22 = LeafFinal.src.len
  pos : live 23 = FullEntry.position block lane

def Slots (data : RV32Memory.Bytes) := RV32Word.load data (top + 120) = LeafFinal.src.len

def word (block : Fin 5) (lane : UInt32) (buf : Buf) (i : Fin 8) :=
  (FullBounds.byte block lane buf i).toUInt32

def saved (data : RV32Memory.Bytes) (block : Fin 5) (lane : UInt32) (buf : Buf) :=
  let d1 := RV32Word.store data (top + 72) (word block lane buf 0)
  let d2 := RV32Word.store d1 (top + 68) (word block lane buf 1)
  RV32Word.store d2 (top + 64) (word block lane buf 2)

structure Ready (block : Fin 5) (lane : UInt32) (before after : Frame.Regs) : Prop where
  stack : after 2 = top
  zero : after 8 = 0
  test : after 10 = FullEntry.position block lane + 11
  ptr : after 18 = Wipe.base + (LeafFinal.src.off + FullEntry.position block lane)
  x19 : after 19 = before 19
  x20 : after 20 = before 20
  src : after 21 = LeafFinal.src.off + FullEntry.position block lane
  len : after 22 = LeafFinal.src.len
  pos : after 23 = FullEntry.position block lane
  x26 : after 26 = before 26
  x27 : after 27 = before 27

private def gateRegs (live : Frame.Regs) (disp : UInt32) (r : Reg) :=
  if r = 8 then 0 else if r = 10 then live 23 + disp else live r

attribute [-instance] instLawfulBCmpCompare_mathlib in
private theorem gateRun {fetch pc target tmp disp} (code : Gate fetch pc target tmp disp)
    (live : Frame.Regs) (data : RV32Memory.Bytes) (zero : live tmp = 0) (nz : tmp ≠ 0)
    (inside : live 23 + disp < live 22) :
    RV32Memory.run fetch LeafSeed.inner 3 ⟨⟨pc, live⟩, data⟩ =
      some ⟨⟨target, gateRegs live disp⟩, data⟩ := by
  obtain ⟨mv, add, branch⟩ := code
  rw [reg_next _ mv, reg_next _ add, reg_next (.branch true 10 22 _) (by
    simpa [execute, UInt32.add_assoc] using branch)]
  simp [RV32Memory.run, execute, Op.eval, State.read, State.write, nz, zero, inside, UInt32.add_assoc]
  constructor
  · rw [← UInt32.add_assoc, UInt32.add_comm (pc + 6), UInt32.sub_add_cancel]
  funext r
  by_cases a : r = 8 <;> by_cases b : r = 10 <;> simp [gateRegs, *]

private theorem spillRun {fetch pc off} (code : Spill fetch pc off) (live : Frame.Regs) (data : RV32Memory.Bytes)
    (sp : live 2 = top) (access : wordAllowed LeafSeed.inner (top + off) = true) :
    RV32Memory.run fetch LeafSeed.inner 1 ⟨⟨pc, live⟩, data⟩ =
      some ⟨⟨pc + 2, live⟩, RV32Word.store data (top + off) (live 10)⟩ := by
  rw [stack_next _ code.1 code.2.1 code.2.2 (by simpa [StackOp.address, State.read, sp] using access)]
  simp [RV32Memory.run, stackExec, StackOp.address, State.read, sp]

private theorem represent {data : RV32Memory.Bytes} {buf : Buf} (rep : Frame.Represents data buf)
    (off value : UInt32) (small : off ≤ 172) :
    Frame.Represents (RV32Word.store data (top + off) value) buf := by
  intro pos bound
  rw [LaneSweep.unchanged apart small (Frame.arena_bound pos bound), rep pos bound]

attribute [-instance] instLawfulBCmpCompare_mathlib in
theorem run {fetch : Fetch} (code : Code fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    {block : Fin 5} {lane : UInt32} (active : lane < 17) {buf : Buf} {data : RV32Memory.Bytes}
    {live : Frame.Regs} (entry : Live block lane live) (slots : Slots data) (rep : Frame.Represents data buf) :
    let mem := saved data block lane buf
    ∃ last, RV32Memory.run fetch LeafSeed.inner 59 ⟨⟨0x60064ad4, live⟩, data⟩ =
      some ⟨⟨0x60064ce4, last⟩, mem⟩ ∧ Ready block lane live last ∧ Frame.Represents mem buf ∧
      RV32Word.load mem (top + 72) = word block lane buf 0 ∧
      RV32Word.load mem (top + 68) = word block lane buf 1 ∧
      RV32Word.load mem (top + 64) = word block lane buf 2 := by
  obtain ⟨branch, l0, s0, g0, l1, s1, g1, l2, s2, nr, ns, lw, g2⟩ := code
  have inside (i : Fin 8) := FullBounds.inside block active i
  have enter : RV32Memory.run fetch LeafSeed.inner 1 ⟨⟨0x60064ad4, live⟩, data⟩ =
      some ⟨⟨0x60064ad8, live⟩, data⟩ := by
    have ok : live 10 < live 22 := by rw [entry.test, entry.len]; exact inside 0
    rw [reg_next _ branch]; simp [RV32Memory.run, execute, State.read, ok]
  obtain ⟨load0, byte0⟩ := FullBounds.read l0 runtime active rep live entry.zero entry.src entry.ptr
  let t0 := FullLoad.registers 0 live data
  let d1 := RV32Word.store data (top + 72) (word block lane buf 0)
  have save0 := spillRun s0 t0 data entry.stack (by decide)
  change t0 10 = word block lane buf 0 at byte0
  rw [byte0] at save0
  have rep1 := represent rep 72 (word block lane buf 0) (by decide)
  have ok0 : t0 23 + 9 < t0 22 := by
    change live 23 + 9 < live 22
    rw [entry.pos, entry.len]; exact inside 1
  have gate0 := gateRun g0 t0 d1 entry.zero (by decide) ok0
  let r1 := gateRegs t0 9
  obtain ⟨load1, byte1⟩ := FullBounds.read l1 runtime active rep1 r1 rfl entry.src entry.ptr
  let t1 := FullLoad.registers 1 r1 d1
  let d2 := RV32Word.store d1 (top + 68) (word block lane buf 1)
  have save1 := spillRun s1 t1 d1 entry.stack (by decide)
  change t1 10 = word block lane buf 1 at byte1
  rw [byte1] at save1
  have rep2 := represent rep1 68 (word block lane buf 1) (by decide)
  have ok1 : t1 23 + 10 < t1 22 := by
    change live 23 + 10 < live 22
    rw [entry.pos, entry.len]; exact inside 2
  have gate1 := gateRun g1 t1 d2 rfl (by decide) ok1
  let r2 := gateRegs t1 10
  obtain ⟨load2, byte2⟩ := FullBounds.read l2 runtime active rep2 r2 rfl entry.src entry.ptr
  let t2 := FullLoad.registers 2 r2 d2
  let d3 := RV32Word.store d2 (top + 64) (word block lane buf 2)
  have save2 := spillRun s2 t2 d2 entry.stack (by decide)
  change t2 10 = word block lane buf 2 at byte2
  rw [byte2] at save2
  have rep3 := represent rep2 64 (word block lane buf 2) (by decide)
  have len : RV32Word.load d3 (top + 120) = LeafFinal.src.len := by
    simpa (disch := decide +kernel) only [d3, d2, d1, XorFrame.load_other] using (show RV32Word.load data (top + 120) = LeafFinal.src.len from slots)
  let restored := fun r : Reg => if r = 22 then LeafFinal.src.len else t2 r
  have reload : RV32Memory.run fetch LeafSeed.inner 1 ⟨⟨0x60064b38, t2⟩, d3⟩ =
      some ⟨⟨0x60064b3a, restored⟩, d3⟩ := by
    have sp : t2 2 = top := entry.stack
    rw [stack_next _ nr ns lw (by change wordAllowed LeafSeed.inner (t2 2 + 120) = true; rw [sp]; decide)]
    simp [RV32Memory.run, stackExec, StackOp.address, State.read, State.write, sp, len]
    funext r
    by_cases h : r = 22 <;> simp [restored, h]
  have ok2 : restored 23 + 11 < restored 22 := by
    change live 23 + 11 < LeafFinal.src.len
    rw [entry.pos]; exact inside 3
  have gate2 := gateRun g2 restored d3 rfl (by decide) ok2
  let r3 := gateRegs restored 11
  have first := (RV32Memory.run_append enter 15).trans load0
  have second := (RV32Memory.run_append ((RV32Memory.run_append first 1).trans save0) 3).trans gate0
  have third := (RV32Memory.run_append second 15).trans load1
  have fourth := (RV32Memory.run_append ((RV32Memory.run_append third 1).trans save1) 3).trans gate1
  have fifth := (RV32Memory.run_append fourth 15).trans load2
  have sixth := (RV32Memory.run_append ((RV32Memory.run_append fifth 1).trans save2) 1).trans reload
  refine ⟨r3, (RV32Memory.run_append sixth 3).trans gate2,
    ⟨entry.stack, rfl, congrArg (· + 11) entry.pos, entry.ptr, rfl, rfl, entry.src, rfl, entry.pos, rfl, rfl⟩,
    rep3, ?_, ?_, RV32Word.load_store _ _ _⟩
  all_goals simp (disch := decide +kernel) only [saved, XorFrame.load_other, RV32Word.load_store]

end LeanKey.Machine.FullFirst

#print axioms LeanKey.Machine.FullFirst.Code
#print axioms LeanKey.Machine.FullFirst.run
