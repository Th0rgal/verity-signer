import verification.RV32BoxCall
import verification.RV32KeygenCall

set_option autoImplicit false

namespace LeanKey.Machine.SpongeSetup

open LeanNative LeanNative.RV32Leaf

def entry : UInt32 := 0x60064df2
def image : List UInt8 := [
  0xbe, 0x84, 0x3a, 0x8c, 0x36, 0x89, 0x32, 0x8b, 0xae, 0x8a, 0x2a, 0x8a,
  0x01, 0x45, 0x81, 0x45, 0x97, 0xd0, 0xff, 0xff, 0xe7, 0x80, 0x20, 0x64,
  0x37, 0x05, 0x00, 0x61, 0x93, 0x09, 0x05, 0x00, 0xe3, 0x91, 0x34, 0x37]

theorem run {fetch : Fetch} (loaded : Loaded fetch entry image)
    (runtime : Loaded fetch Wipe.boxPC Wipe.boxBytes) (regs : Frame.Regs)
    (base : regs 15 = Wipe.base) :
    ∃ final, RV32Leaf.run fetch 17 ⟨entry, regs⟩ = some ⟨0x60064e16, final⟩ ∧
      final 2 = regs 2 ∧ final 9 = Wipe.base ∧ final 19 = Wipe.base ∧
      final 20 = regs 10 ∧ final 21 = regs 11 ∧ final 22 = regs 12 ∧
      final 18 = regs 13 ∧ final 24 = regs 14 ∧ final 3 = regs 3 ∧ final 4 = regs 4 := by
  simp only [Loaded, image, entry, UInt32.reduceAdd] at loaded
  have code : BoxCall.Code fetch 0x60064dfe 0xffffd000 0x642 := by
    unfold BoxCall.Code
    simp only [fetchInst, halfword, UInt32.reduceAdd, loaded]
    decide +kernel
  unfold entry
  arenaCallInsn (.compact .add 9 0 15) using loaded
  arenaCallInsn (.compact .add 24 0 14) using loaded
  arenaCallInsn (.compact .add 18 0 13) using loaded
  arenaCallInsn (.compact .add 22 0 12) using loaded
  arenaCallInsn (.compact .add 21 0 11) using loaded
  arenaCallInsn (.compact .add 20 0 10) using loaded
  simp only [execute, State.write, UInt32.reduceAdd]
  rw [run_append (BoxCall.call runtime code _) 3]
  arenaCallInsn (.immediate 10 0 0x61000000) using loaded
  arenaCallInsn (.immediate 19 10 0) using loaded
  arenaCallInsn (.equality false false 9 19 0xb62) using loaded
  simp [RV32Leaf.run, execute, Op.eval, State.read, State.write, Wipe.called, base, Wipe.base]

end LeanKey.Machine.SpongeSetup

#print axioms LeanKey.Machine.SpongeSetup.run
