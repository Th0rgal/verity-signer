import verification.RV32SealRange

set_option autoImplicit false

namespace LeanKey.Machine.SealMiddle

open LeanNative LeanNative.RV32Leaf

def entry : UInt32 := 0x6006601a
def image : List UInt8 := [
  0x63, 0x06, 0x09, 0x00, 0x19, 0x65, 0x93, 0x04, 0x85, 0x9d, 0x19, 0xa0,
  0x9d, 0x64, 0x99, 0x14, 0x01, 0x45, 0x81, 0x45, 0x97, 0xc0, 0xff, 0xff,
  0xe7, 0x80, 0x60, 0x41, 0x37, 0x05, 0x00, 0x61, 0x13, 0x0a, 0x05, 0x00,
  0x33, 0x05, 0x9a, 0x00, 0x23, 0x00, 0x05, 0x00, 0x85, 0x04, 0x05, 0x49,
  0xc1, 0x69, 0x01, 0xa8]

def start (flag : UInt8) : UInt32 := if flag = 0 then 28646 else 23000

open SealRange (Kept)

local macro "consume " pc:num inst:term " using " bytes:ident : tactic =>
  `(tactic| (rw [run_next (inst := $inst) (by
               change fetchInst _ $pc = _
               simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]; rfl)]))

private theorem kept_cases (reg : Reg) (h : reg = 2 ∨ reg = 3 ∨ reg = 4 ∨ 21 ≤ reg ∧ reg ≤ 27) :
    reg = 2 ∨ reg = 3 ∨ reg = 4 ∨ reg = 21 ∨ reg = 22 ∨ reg = 23 ∨
      reg = 24 ∨ reg = 25 ∨ reg = 26 ∨ reg = 27 := by
  revert h reg
  decide

local macro "kept" : tactic =>
  `(tactic| (intro reg hr
             rcases kept_cases reg hr with h | h | h | h | h | h | h | h | h | h
             all_goals subst reg; rfl))

private theorem select {fetch : Fetch} (loaded : Loaded fetch entry image)
    (regs : Reg → UInt32) (flag : UInt8) (input : regs 18 = flag.toUInt32) :
    ∃ middle, run fetch (if flag = 0 then 3 else 4) ⟨entry, regs⟩ =
      some ⟨0x6006602a, middle⟩ ∧ middle 9 = start flag ∧ Kept regs middle := by
  simp only [Loaded, entry, image, UInt32.reduceAdd] at loaded
  by_cases zero : flag = 0
  · subst flag
    simp only [entry, start, ↓reduceIte]
    consume 0x6006601a (.equality false true 18 0 12) using loaded
    simp [execute, State.read, input]
    consume 0x60066026 (.li 9 28672) using loaded
    consume 0x60066028 (.addi 9 0xffffffe6) using loaded
    simp [run, execute, State.read, State.write]
    kept
  · have nz : flag.toUInt32 ≠ 0 := fun h => zero (UInt8.toUInt32_inj.mp h)
    simp only [entry, start, zero, ↓reduceIte]
    consume 0x6006601a (.equality false true 18 0 12) using loaded
    simp [execute, State.read, input, nz]
    consume 0x6006601e (.li 10 24576) using loaded
    consume 0x60066020 (.immediate 9 10 0xfffff9d8) using loaded
    consume 0x60066024 (.jump 6) using loaded
    simp [run, execute, State.read, State.write]
    kept

theorem init {fetch : Fetch} (loaded : Loaded fetch entry image)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes)
    (regs : Reg → UInt32) (flag : UInt8) (input : regs 18 = flag.toUInt32)
    (data : RV32Memory.Bytes) (allowed : RV32Memory.Writable) (permits : Wipe.Permits allowed) :
    ∃ final, RV32Memory.run fetch allowed ((if flag = 0 then 3 else 4) + 16)
      ⟨⟨entry, regs⟩, data⟩ =
      some ⟨⟨0x6006605c, final⟩, RV32Memory.put data (Wipe.base + start flag) 0⟩ ∧
      final 9 = start flag + 1 ∧ final 19 = 65536 ∧ final 20 = Wipe.base ∧ Kept regs final := by
  obtain ⟨middle, selected, index, stable⟩ := select loaded regs flag input
  simp only [Loaded, entry, image, UInt32.reduceAdd] at loaded
  have code : BoxCall.Code fetch 0x6006602a 0xffffc000 0x416 := by
    unfold BoxCall.Code
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]
    decide +kernel
  have beforeStore : ∃ atStore, run fetch 11 ⟨0x6006602a, middle⟩ = some ⟨0x60066042, atStore⟩ ∧
      atStore 10 = Wipe.base + start flag ∧ atStore 9 = start flag ∧
      atStore 20 = Wipe.base ∧ Kept middle atStore := by
    rw [run_append (BoxCall.call runtime code middle) 3]
    consume 0x60066036 (.immediate 10 0 0x61000000) using loaded
    consume 0x6006603a (.immediate 20 10 0) using loaded
    consume 0x6006603e (.alu .add 10 20 9) using loaded
    simp [run, execute, State.read, State.write, Op.eval, Wipe.called, Wipe.base, index]
    kept
  obtain ⟨atStore, ran, addr, ix, base, unchanged⟩ := beforeStore
  have access : allowed (Wipe.base + start flag) = true := by
    unfold start
    split <;> apply permits <;> decide
  have tail : ∃ final, run fetch 4 ⟨0x60066046, atStore⟩ = some ⟨0x6006605c, final⟩ ∧
      final 9 = start flag + 1 ∧ final 19 = 65536 ∧ final 20 = Wipe.base ∧ Kept atStore final := by
    consume 0x60066046 (.addi 9 1) using loaded
    consume 0x60066048 (.li 18 1) using loaded
    consume 0x6006604a (.li 19 65536) using loaded
    consume 0x6006604c (.jump 16) using loaded
    simp [run, execute, State.read, State.write, ix, base]
    kept
  obtain ⟨final, last, counter, limit, arena, rest⟩ := tail
  refine ⟨final, ?_, counter, limit, arena, fun reg h =>
    ((rest reg h).trans (unchanged reg h)).trans (stable reg h)⟩
  rw [RV32Memory.run_append (RV32Memory.lift_run selected allowed data) 16,
      RV32Memory.run_append (RV32Memory.lift_run ran allowed data) 5,
      RV32Memory.store_next ⟨10, 0, 0⟩]
  case notReg =>
    change fetchInst fetch 0x60066042 = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]; rfl
  case decoded =>
    change RV32Memory.storeAt fetch 0x60066042 = _
    simp only [RV32Memory.storeAt, halfword, UInt32.reduceAdd, loaded]; rfl
  case permitted => simpa [RV32Memory.Store.address, State.read, addr] using access
  simpa [RV32Memory.write, RV32Memory.Store.address, State.read, addr] using
    RV32Memory.lift_run last allowed (RV32Memory.put data (Wipe.base + start flag) 0)

end LeanKey.Machine.SealMiddle

#print axioms LeanKey.Machine.SealMiddle.init
