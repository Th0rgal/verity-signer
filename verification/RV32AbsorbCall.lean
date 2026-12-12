import verification.RV32KeygenCall

set_option autoImplicit false

namespace LeanKey.Machine.AbsorbCall

open LeanNative LeanNative.RV32Leaf

def entry : UInt32 := 0x6006577a
def test : List UInt8 := [0x13, 0x05, 0x80, 0x08, 0x81, 0x44, 0x63, 0x65, 0xab, 0x04]
def short : UInt32 := 0x600657ca
def image : List UInt8 := [0x85, 0x46, 0x56, 0x85, 0xda, 0x85, 0x52, 0x86, 0x26, 0x87,
  0xce, 0x87, 0x01, 0x48, 0x97, 0xf0, 0xff, 0xff, 0xe7, 0x80, 0x60, 0x91]

theorem run {fetch : Fetch} (gate : Loaded fetch entry test) (loaded : Loaded fetch short image)
    (regs : Frame.Regs) (small : regs 22 < 136) :
    ∃ last, RV32Leaf.run fetch 12 ⟨entry, regs⟩ = some ⟨0x600640ee, last⟩ ∧
      last 1 = 0x600657e0 ∧ last 10 = regs 21 ∧ last 11 = regs 22 ∧ last 12 = regs 20 ∧
      last 13 = 1 ∧ last 14 = 0 ∧ last 15 = regs 19 ∧ last 16 = 0 ∧ Preserved regs last := by
  simp only [Loaded, test, entry, UInt32.reduceAdd] at gate
  simp only [Loaded, image, short, UInt32.reduceAdd] at loaded
  unfold entry
  arenaCallInsn (.immediate 10 0 136) using gate
  arenaCallInsn (.li 9 0) using gate
  arenaCallInsn (.branch true 22 10 74) using gate
  simp [execute, State.read, State.write, small]
  arenaCallInsn (.li 13 1) using loaded
  arenaCallInsn (.compact .add 10 0 21) using loaded
  arenaCallInsn (.compact .add 11 0 22) using loaded
  arenaCallInsn (.compact .add 12 0 20) using loaded
  arenaCallInsn (.compact .add 14 0 9) using loaded
  arenaCallInsn (.compact .add 15 0 19) using loaded
  arenaCallInsn (.li 16 0) using loaded
  arenaCallInsn (.auipc 1 0xfffff000) using loaded
  arenaCallInsn (.jalr 1 1 0xfffff916) using loaded
  simp [RV32Leaf.run, execute, Op.eval, State.read, State.write]
  provePreserved

end LeanKey.Machine.AbsorbCall

#print axioms LeanKey.Machine.AbsorbCall.run
