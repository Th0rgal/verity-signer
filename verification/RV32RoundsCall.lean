import verification.RV32KeygenCall

set_option autoImplicit false

namespace LeanKey.Machine.RoundsCall

open LeanNative LeanNative.RV32Leaf

def entry : UInt32 := 0x600657e0
def target : UInt32 := 0x6006244e
def image : List UInt8 := [0x81, 0x45, 0x97, 0xd0, 0xff, 0xff, 0xe7, 0x80, 0xc0, 0xc6]

def registers (regs : Frame.Regs) : Frame.Regs := fun reg =>
  if reg = 1 then 0x600657ea else if reg = 11 then 0 else regs reg

theorem run {fetch : Fetch} (loaded : Loaded fetch entry image) (regs : Frame.Regs) :
    RV32Leaf.run fetch 3 ⟨entry, regs⟩ = some ⟨target, registers regs⟩ := by
  simp only [Loaded, image, entry, UInt32.reduceAdd] at loaded
  unfold entry
  arenaCallInsn (.li 11 0) using loaded
  arenaCallInsn (.auipc 1 0xffffd000) using loaded
  arenaCallInsn (.jalr 1 1 0xfffffc6c) using loaded
  simp [RV32Leaf.run, execute, State.read, State.write, target]
  funext reg
  by_cases link : reg = 1 <;> by_cases arg : reg = 11 <;> simp_all [registers]

end LeanKey.Machine.RoundsCall

#print axioms LeanKey.Machine.RoundsCall.run
