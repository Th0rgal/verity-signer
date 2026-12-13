import verification.RV32LaneResume
import verification.RV32SpongeFrame

set_option autoImplicit false
namespace LeanKey.Machine.LeafRequest
open LeanNative LeanNative.RV32Memory LeanKey.Fast

structure Entered (dst : Region) (caller : Machine) : Prop where
  pc : caller.cpu.pc = SpongeFrame.entry
  tag : caller.cpu.regs 10 = 1
  src : caller.cpu.regs 11 = 3200
  len : caller.cpu.regs 12 = 688
  dest : caller.cpu.regs 13 = dst.off
  count : caller.cpu.regs 14 = dst.len
  base : caller.cpu.regs 15 = Wipe.base
  size : dst.len = 18
  stack : caller.cpu.regs 2 = 0x611fff80
  rep : Frame.Represents caller.data (LaneResume.snapshot caller.data)

end LeanKey.Machine.LeafRequest

#print axioms LeanKey.Machine.LeafRequest.Entered
