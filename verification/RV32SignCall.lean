import verification.RV32KeygenCall

set_option autoImplicit false

namespace LeanKey.Machine.SignCall

open LeanNative.RV32Leaf

def entry : UInt32 := 0x60073fda
def target : UInt32 := 0x6006a83a
def link : UInt32 := 0x60073fec
def image : List UInt8 := [
  0x37, 0x05, 0x00, 0x61, 0x13, 0x04, 0x05, 0x00, 0x22, 0x85,
  0x97, 0x70, 0xff, 0xff, 0xe7, 0x80, 0x60, 0x85]

theorem call {fetch : Fetch} (loaded : Loaded fetch entry image) (regs : Frame.Regs) :
    ∃ final, run fetch 5 ⟨entry, regs⟩ = some ⟨target, final⟩ ∧ final 1 = link ∧
      final 10 = Wipe.base ∧ final 8 = Wipe.base ∧ Preserved regs final := by
  simp only [Loaded, image, entry, UInt32.reduceAdd] at loaded
  unfold entry target link
  proveArenaCall 0xffff7000 0xfffff856 using loaded

end LeanKey.Machine.SignCall

#print axioms LeanKey.Machine.SignCall.call
