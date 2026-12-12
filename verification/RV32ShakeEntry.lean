import verification.RV32KeygenCall

set_option autoImplicit false

namespace LeanKey.Machine.ShakeEntry

open LeanNative LeanNative.RV32Leaf

def entry : UInt32 := 0x60070dbc
def image : List UInt8 := [
  0x7d, 0x45, 0x93, 0x05, 0xc0, 0x2b, 0x13, 0x06, 0x80, 0x04, 0x93, 0x06, 0x00, 0x1b,
  0x13, 0x07, 0x20, 0x03, 0xa2, 0x87, 0x97, 0x40, 0xff, 0xff, 0xe7, 0x80, 0x60, 0x00]

theorem run {fetch : Fetch} (loaded : Loaded fetch entry image) (regs : Frame.Regs)
    (base : regs 8 = Wipe.base) :
    ∃ final, RV32Leaf.run fetch 8 ⟨entry, regs⟩ = some ⟨0x60064dd6, final⟩ ∧
      final 1 = 0x60070dd8 ∧ final 10 = 31 ∧ final 11 = 700 ∧ final 12 = 72 ∧
      final 13 = 432 ∧ final 14 = 50 ∧ final 15 = Wipe.base ∧
      final 16 = regs 16 ∧ final 17 = regs 17 ∧ Preserved regs final ∧ final 8 = Wipe.base := by
  simp only [Loaded, image, entry, UInt32.reduceAdd] at loaded
  unfold entry
  arenaCallInsn (.li 10 31) using loaded
  arenaCallInsn (.immediate 11 0 700) using loaded
  arenaCallInsn (.immediate 12 0 72) using loaded
  arenaCallInsn (.immediate 13 0 432) using loaded
  arenaCallInsn (.immediate 14 0 50) using loaded
  arenaCallInsn (.compact .add 15 0 8) using loaded
  arenaCallInsn (.auipc 1 0xffff4000) using loaded
  arenaCallInsn (.jalr 1 1 6) using loaded
  simp [RV32Leaf.run, execute, Op.eval, State.read, State.write, base]
  provePreserved

end LeanKey.Machine.ShakeEntry

#print axioms LeanKey.Machine.ShakeEntry.run
