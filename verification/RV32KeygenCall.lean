import verification.RV32MessageBlock

set_option autoImplicit false

namespace LeanKey.Machine.KeygenCall

open LeanNative.RV32Leaf

def entry : UInt32 := 0x60073ec4
def target : UInt32 := 0x60070830
def link : UInt32 := 0x60073ed6
def image : List UInt8 := [
  0x37, 0x05, 0x00, 0x61, 0x13, 0x04, 0x05, 0x00, 0x22, 0x85,
  0x97, 0xd0, 0xff, 0xff, 0xe7, 0x80, 0x20, 0x96]

local macro "consume " pc:num inst:term " using " bytes:ident : tactic =>
  `(tactic| (rw [run_next (inst := $inst) (by
               try simp [execute, State.read, State.write]
               change fetchInst _ $pc = _
               simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]; rfl)]))

theorem call {fetch : Fetch} (loaded : Loaded fetch entry image) (regs : Frame.Regs) :
    ∃ final, run fetch 5 ⟨entry, regs⟩ = some ⟨target, final⟩ ∧ final 1 = link ∧
      final 10 = Wipe.base ∧ final 8 = Wipe.base ∧ Preserved regs final := by
  simp only [Loaded, image, entry, UInt32.reduceAdd] at loaded
  unfold entry
  consume 0x60073ec4 (.immediate 10 0 0x61000000) using loaded
  consume 0x60073ec8 (.immediate 8 10 0) using loaded
  consume 0x60073ecc (.compact .add 10 0 8) using loaded
  consume 0x60073ece (.auipc 1 0xffffd000) using loaded
  consume 0x60073ed2 (.jalr 1 1 0xfffff962) using loaded
  simp [run, execute, State.read, State.write, Op.eval, target, link, Wipe.base]
  provePreserved

end LeanKey.Machine.KeygenCall

#print axioms LeanKey.Machine.KeygenCall.call
