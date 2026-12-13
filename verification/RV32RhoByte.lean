import verification.RV32CopyBlock

set_option autoImplicit false

namespace LeanKey.Machine.RhoByte

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def Body (fetch : Fetch) (pc : UInt32) (src : Reg) (off slot : UInt32) (short : Bool) : Prop :=
  fetchInst fetch pc = none ∧ storeAt fetch pc = none ∧ stackAt fetch pc = none ∧
  loadAt fetch pc = some ⟨src, 10, off⟩ ∧
  fetchInst fetch (pc + 4) = none ∧ storeAt fetch (pc + 4) = none ∧
  if short then stackAt fetch (pc + 4) = some ⟨true, 10, slot⟩
  else stackAt fetch (pc + 4) = none ∧ loadAt fetch (pc + 4) = none ∧
    wordAt fetch (pc + 4) = some ⟨true, 2, 10, slot⟩

instance (fetch : Fetch) (pc : UInt32) (src : Reg) (off slot : UInt32) (short : Bool) :
    Decidable (Body fetch pc src off slot short) := by
  unfold Body
  cases short <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> infer_instance

def Code (fetch : Fetch) (pc : UInt32) (src : Reg) (off slot : UInt32) (short : Bool) : Prop :=
  CopyBlock.Call fetch pc ∧ Body fetch (pc + 12) src off slot short

instance (fetch : Fetch) (pc : UInt32) (src : Reg) (off slot : UInt32) (short : Bool) :
    Decidable (Code fetch pc src off slot short) := by unfold Code; infer_instance

def registers (regs : Reg → UInt32) (value : UInt32) (r : Reg) : UInt32 :=
  if r = 10 then value else regs r

theorem body {fetch : Fetch} {pc off slot : UInt32} {src : Reg} {short : Bool}
    (code : Body fetch pc src off slot short) (allowed : Writable) (regs : Reg → UInt32)
    (data : Bytes) (addr : UInt32) (address : (State.mk pc regs).read src + off = addr)
    (readable : allowed addr = true) (access : wordAllowed allowed (regs 2 + slot) = true) :
    let value := (data addr).toUInt32
    RV32Memory.run fetch allowed 2 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + (if short then 6 else 8), registers regs value⟩,
        RV32Word.store data (regs 2 + slot) value⟩ := by
  obtain ⟨nr, ns, nt, lb, sr, ss, store⟩ := code
  dsimp only
  rw [load_next ⟨src, 10, off⟩ nr ns nt lb (by change allowed (_ + off) = true; rwa [address])]
  let mid := readByte ⟨⟨pc, regs⟩, data⟩ ⟨src, 10, off⟩
  cases short
  · obtain ⟨st, sl, sw⟩ := store
    refine (word_next (state := mid) (allowed := allowed) (fuel := 0)
      ⟨true, 2, 10, slot⟩ sr ss st sl sw (by exact access)).trans ?_
    dsimp only [mid]
    simp [RV32Memory.run, wordExec, WordOp.address, readByte, Load.address,
      State.write, State.read, UInt32.add_assoc, ← address]
    funext r
    by_cases h : r = 10 <;> simp [registers, h]
  · refine (stack_next (state := mid) (allowed := allowed) (fuel := 0)
      ⟨true, 10, slot⟩ sr ss store (by exact access)).trans ?_
    dsimp only [mid]
    simp [RV32Memory.run, stackExec, StackOp.address,
      readByte, Load.address, State.write, State.read, UInt32.add_assoc, ← address]
    funext r
    by_cases h : r = 10 <;> simp [registers, h]

theorem run {fetch : Fetch} {pc off slot : UInt32} {src : Reg} {short : Bool}
    (code : Code fetch pc src off slot short) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (regs : Reg → UInt32) (data : Bytes) (addr : UInt32)
    (address : (State.mk (pc + 12) (Wipe.called regs (pc + 12))).read src + off = addr)
    (readable : allowed addr = true) (access : wordAllowed allowed (regs 2 + slot) = true) :
    let value := (data addr).toUInt32
    RV32Memory.run fetch allowed 10 ⟨⟨pc, regs⟩, data⟩ =
      some ⟨⟨pc + (if short then 18 else 20), registers (Wipe.called regs (pc + 12)) value⟩,
        RV32Word.store data (regs 2 + slot) value⟩ := by
  obtain ⟨call, spill⟩ := code
  refine (RV32Memory.run_append (lift_run (BoxCall.call runtime call regs) allowed data) 2).trans ?_
  have step := body spill allowed _ data addr address readable access
  cases short <;> simpa [UInt32.add_assoc, Wipe.called] using step

def First (fetch : Fetch) : Prop :=
  CopyBlock.Call fetch 0x60062f5c ∧
  fetchInst fetch 0x60062f68 = some (.alu .add 27 24 21) ∧
  Body fetch 0x60062f6c 27 8 368 false

instance (fetch : Fetch) : Decidable (First fetch) := by unfold First; infer_instance

theorem first {fetch : Fetch} (code : First fetch) (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (allowed : Writable) (regs : Reg → UInt32) (data : Bytes)
    (readable : allowed (regs 24 + regs 21 + 8) = true)
    (access : wordAllowed allowed (regs 2 + 368) = true) :
    let base := regs 24 + regs 21
    let value := (data (base + 8)).toUInt32
    let ready := fun r => if r = 27 then base else Wipe.called regs 0x60062f68 r
    RV32Memory.run fetch allowed 11 ⟨⟨0x60062f5c, regs⟩, data⟩ =
      some ⟨⟨0x60062f74, registers ready value⟩, RV32Word.store data (regs 2 + 368) value⟩ := by
  obtain ⟨call, add, spill⟩ := code
  refine (RV32Memory.run_append (lift_run (BoxCall.call runtime call regs) allowed data) 3).trans ?_
  rw [reg_next _ add]
  let ready := fun r => if r = 27 then regs 24 + regs 21 else Wipe.called regs 0x60062f68 r
  have step := body spill allowed ready data _ (by rfl) readable access
  have eqRegs : (execute ⟨0x60062f68, Wipe.called regs 0x60062f68⟩ (.alu .add 27 24 21)).regs =
      ready := by
    funext r
    by_cases h : r = 27 <;> simp [ready, execute, Op.eval, State.read, State.write, Wipe.called, h]
  change RV32Memory.run fetch allowed 2 ⟨⟨0x60062f6c,
    (execute ⟨0x60062f68, Wipe.called regs 0x60062f68⟩ (.alu .add 27 24 21)).regs⟩, data⟩ = _
  rw [eqRegs]
  exact step

end LeanKey.Machine.RhoByte

#print axioms LeanKey.Machine.RhoByte.body
#print axioms LeanKey.Machine.RhoByte.run
#print axioms LeanKey.Machine.RhoByte.first
