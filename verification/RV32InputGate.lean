import verification.RV32Frame

set_option autoImplicit false

namespace LeanKey.Machine.InputGate

open LeanNative LeanNative.RV32Leaf LeanNative.RV32Memory

def entry : UInt32 := 0x60064212
def image : List UInt8 := [0xee, 0xc6, 0xe6, 0x9d, 0xe6, 0xda, 0xda, 0xdc, 0x4e, 0xda,
  0x63, 0x88, 0x09, 0x0a, 0x63, 0xf4, 0x6d, 0x15]
def Code (fetch : Fetch) := Loaded fetch entry image

def Access (allowed : Writable) (top : UInt32) : Prop :=
  wordAllowed allowed (top + 76) = true ∧ wordAllowed allowed (top + 116) = true ∧
  wordAllowed allowed (top + 120) = true ∧ wordAllowed allowed (top + 52) = true

def registers (regs : Frame.Regs) : Frame.Regs := fun reg =>
  if reg = 27 then regs 27 + regs 25 else regs reg

def saved (regs : Frame.Regs) (data : RV32Memory.Bytes) :=
  let data := RV32Word.store data (regs 2 + 76) (regs 27)
  let data := RV32Word.store data (regs 2 + 116) (regs 25)
  let data := RV32Word.store data (regs 2 + 120) (regs 22)
  RV32Word.store data (regs 2 + 52) (regs 19)

local macro "spill " pc:num reg:num offset:num " using " bytes:ident access:ident : tactic =>
  `(tactic| rw [stack_next ⟨true, $reg, $offset⟩
    (by change fetchInst _ $pc = _; simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]; rfl)
    (by change storeAt _ $pc = _; simp only [storeAt, halfword, UInt32.reduceAdd, ($bytes)]; rfl)
    (by change stackAt _ $pc = _; simp only [stackAt, halfword, UInt32.reduceAdd, ($bytes)]; rfl)
    (by exact $access)])

theorem test {fetch : Fetch} (code : Code fetch) (allowed : Writable) (regs : Frame.Regs)
    (access : Access allowed (regs 2)) (data : RV32Memory.Bytes) :
    RV32Memory.run fetch allowed 6 ⟨⟨entry, regs⟩, data⟩ = some
      ⟨⟨if regs 19 = 0 then 0x600642cc else 0x60064220, registers regs⟩, saved regs data⟩ := by
  obtain ⟨first, second, third, fourth⟩ := access
  simp only [Code, Loaded, entry, image, UInt32.reduceAdd] at code
  spill 0x60064212 27 76 using code first
  rw [reg_next (.compact .add 27 27 25) (by
    change fetchInst _ 0x60064214 = _; simp only [fetchInst, halfword, UInt32.reduceAdd, code]; rfl)]
  spill 0x60064216 25 116 using code second
  spill 0x60064218 22 120 using code third
  spill 0x6006421a 19 52 using code fourth
  rw [reg_next (.equality false true 19 0 0xb0) (by
    change fetchInst _ 0x6006421c = _; simp only [fetchInst, halfword, UInt32.reduceAdd, code]; rfl)]
  by_cases zero : regs 19 = 0 <;>
    simp [RV32Memory.run, stackExec, StackOp.address, execute, State.read, State.write,
      Op.eval, entry, saved, zero] <;> funext reg <;>
    by_cases isZero : reg = 0 <;> simp [registers, isZero]

def nextPC (pos len : UInt32) : UInt32 := if pos < len then 0x60064224 else 0x60064368

theorem run {fetch : Fetch} (code : Code fetch) (allowed : Writable) (regs : Frame.Regs)
    (access : Access allowed (regs 2)) (data : RV32Memory.Bytes) (final : regs 19 ≠ 0) :
    RV32Memory.run fetch allowed 7 ⟨⟨entry, regs⟩, data⟩ = some
      ⟨⟨nextPC (regs 27 + regs 25) (regs 22), registers regs⟩, saved regs data⟩ := by
  have start := test code allowed regs access data
  rw [ite_eq_right final] at start
  rw [RV32Memory.run_append start 1, reg_next (.branch false 27 22 0x148)]
  · by_cases inside : regs 27 + regs 25 < regs 22 <;>
      simp [RV32Memory.run, execute, State.read, registers, nextPC, inside]
  · simp only [Code, Loaded, entry, image, UInt32.reduceAdd] at code
    change fetchInst _ 0x60064220 = _
    simp only [fetchInst, halfword, UInt32.reduceAdd, code]; rfl

theorem end_not_read (len : UInt32) : nextPC len len ≠ 0x60064224 := by simp [nextPC]

theorem zero {fetch : Fetch} (code : Code fetch)
    (clear : fetchInst fetch 0x60064368 = some (.li 24 0))
    (allowed : Writable) (regs : Frame.Regs) (access : Access allowed (regs 2))
    (data : RV32Memory.Bytes) (final : regs 19 ≠ 0) (outside : ¬ regs 25 + regs 27 < regs 22) :
    RV32Memory.run fetch allowed 8 ⟨⟨entry, regs⟩, data⟩ = some
      ⟨⟨0x6006436a, fun reg => if reg = 24 then 0 else registers regs reg⟩, saved regs data⟩ := by
  have start := run code allowed regs access data final
  rw [nextPC, UInt32.add_comm (regs 27), ite_eq_right outside] at start
  rw [RV32Memory.run_append start 1, reg_next _ clear]
  simp [RV32Memory.run, execute, State.write]
  funext reg
  by_cases zero : reg = 0 <;> simp [zero]

end LeanKey.Machine.InputGate

#print axioms LeanKey.Machine.InputGate.test
#print axioms LeanKey.Machine.InputGate.run
#print axioms LeanKey.Machine.InputGate.end_not_read
#print axioms LeanKey.Machine.InputGate.zero
