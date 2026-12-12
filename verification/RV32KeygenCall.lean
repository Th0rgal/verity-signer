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

macro "arenaCallInsn " inst:term " using " bytes:ident : tactic =>
  `(tactic| (rw [run_next (inst := $inst) (by
               try simp [execute, State.read, State.write]
               simp only [fetchInst, halfword, UInt32.reduceAdd, ($bytes)]; rfl)]))

macro "proveArenaCall " upper:num lower:num " using " bytes:ident : tactic =>
  `(tactic| (arenaCallInsn (.immediate 10 0 0x61000000) using $bytes
             arenaCallInsn (.immediate 8 10 0) using $bytes
             arenaCallInsn (.compact .add 10 0 8) using $bytes
             arenaCallInsn (.auipc 1 $upper) using $bytes
             arenaCallInsn (.jalr 1 1 $lower) using $bytes
             simp [run, execute, State.read, State.write, Op.eval, Wipe.base]
             provePreserved))

theorem call {fetch : Fetch} (loaded : Loaded fetch entry image) (regs : Frame.Regs) :
    ∃ final, run fetch 5 ⟨entry, regs⟩ = some ⟨target, final⟩ ∧ final 1 = link ∧
      final 10 = Wipe.base ∧ final 8 = Wipe.base ∧ Preserved regs final := by
  simp only [Loaded, image, entry, UInt32.reduceAdd] at loaded
  unfold entry target link
  proveArenaCall 0xffffd000 0xfffff962 using loaded

end LeanKey.Machine.KeygenCall

#print axioms LeanKey.Machine.KeygenCall.call
