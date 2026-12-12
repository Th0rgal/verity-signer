import verification.RV32SealRange

set_option autoImplicit false

namespace LeanKey.Machine.SealStart

open LeanNative LeanNative.RV32Leaf

def entry : UInt32 := 0x60065fca

def image : List UInt8 := [
  0xaa, 0x84, 0x01, 0x45, 0x81, 0x45, 0x97, 0xc0, 0xff, 0xff, 0xe7, 0x80,
  0x40, 0x47, 0xb7, 0x09, 0x00, 0x61, 0x13, 0x84, 0x09, 0x00, 0x63, 0x98,
  0x84, 0x0a, 0x03, 0x49, 0x64, 0x28, 0x01, 0x45, 0x81, 0x45, 0x97, 0xc0,
  0xff, 0xff, 0xe7, 0x80, 0x80, 0x45, 0x23, 0x80, 0x09, 0x00, 0x93, 0x04,
  0x14, 0x00, 0x19, 0x65, 0x13, 0x05, 0x85, 0x9d, 0x2a, 0x94]

open SealRange (Kept)

local macro "decodeAt " bytes:ident : tactic =>
  `(tactic| (simp only [fetchInst, RV32Memory.loadAt, RV32Memory.stackAt, RV32Memory.storeAt,
              halfword, UInt32.reduceAdd, ($bytes)]; first | rfl | decide +kernel))

local macro "regAt " pc:num inst:term " using " bytes:ident : tactic =>
  `(tactic| rw [RV32Memory.reg_next $inst (by
    change fetchInst _ $pc = _
    decodeAt $bytes)])

theorem run {fetch : Fetch} (loaded : Loaded fetch entry image)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (allowed : RV32Memory.Writable)
    (access : allowed (Wipe.base + 646) = true) (writable : allowed Wipe.base = true)
    (regs : Reg → UInt32) (data : RV32Memory.Bytes) (ptr : regs 10 = Wipe.base) :
    ∃ final, RV32Memory.run fetch allowed 26 ⟨⟨entry, regs⟩, data⟩ =
      some ⟨⟨0x60066004, final⟩, RV32Memory.put data Wipe.base 0⟩ ∧
      final 9 = Wipe.base + 1 ∧ final 8 = Wipe.base + 23000 ∧
      final 18 = (data (Wipe.base + 646)).toUInt32 ∧ Kept regs final := by
  simp only [Loaded, image, entry, UInt32.reduceAdd] at loaded
  have first : BoxCall.Code fetch 0x60065fcc 0xffffc000 0x474 := by
    unfold BoxCall.Code
    refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩ <;> decodeAt loaded
  have second : BoxCall.Code fetch 0x60065fe8 0xffffc000 0x458 := by
    unfold BoxCall.Code
    refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩ <;> decodeAt loaded
  regAt 0x60065fca (.compact .add 9 0 10) using loaded
  simp [execute, State.read, State.write, Op.eval, ptr, entry]
  rw [RV32Memory.run_append (RV32Memory.lift_run (BoxCall.call runtime first _) allowed _) 17]
  regAt 0x60065fd8 (.immediate 19 0 Wipe.base) using loaded
  regAt 0x60065fdc (.immediate 8 19 0) using loaded
  regAt 0x60065fe0 (.equality false false 9 8 0xb0) using loaded
  simp [execute, State.read, State.write, Wipe.called]
  rw [RV32Memory.load_next ⟨8, 18, 646⟩]
  case notReg => change fetchInst fetch 0x60065fe4 = _; decodeAt loaded
  case notByte => change RV32Memory.storeAt fetch 0x60065fe4 = _; decodeAt loaded
  case notStack => change RV32Memory.stackAt fetch 0x60065fe4 = _; decodeAt loaded
  case decoded => change RV32Memory.loadAt fetch 0x60065fe4 = _; decodeAt loaded
  case permitted => simpa [RV32Memory.Load.address, State.read] using access
  simp [RV32Memory.readByte, RV32Memory.Load.address, State.read, State.write]
  rw [RV32Memory.run_append (RV32Memory.lift_run (BoxCall.call runtime second _) allowed _) 5]
  rw [RV32Memory.store_next ⟨19, 0, 0⟩]
  case notReg => change fetchInst fetch 0x60065ff4 = _; decodeAt loaded
  case decoded => change RV32Memory.storeAt fetch 0x60065ff4 = _; decodeAt loaded
  case permitted =>
    simpa [RV32Memory.Store.address, State.read, Wipe.called, RV32Memory.readByte, State.write] using writable
  regAt 0x60065ff8 (.immediate 9 8 1) using loaded
  regAt 0x60065ffc (.li 10 24576) using loaded
  regAt 0x60065ffe (.immediate 10 10 0xfffff9d8) using loaded
  regAt 0x60066002 (.compact .add 8 8 10) using loaded
  simp [RV32Memory.run, RV32Memory.write, RV32Memory.Store.address, execute, State.read,
    State.write, Wipe.called, Op.eval]
  intro reg member
  have cases : reg ∈ ([2, 3, 4, 21, 22, 23, 24, 25, 26, 27] : List Reg) := by
    simp only [List.mem_cons, List.not_mem_nil, Fin.ext_iff, Fin.le_def] at *
    omega
  simp only [List.mem_cons, List.not_mem_nil] at cases
  rcases cases with h | h | h | h | h | h | h | h | h | h | h <;> first | subst reg; rfl | contradiction

end LeanKey.Machine.SealStart

#print axioms LeanKey.Machine.SealStart.run
