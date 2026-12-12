import LeanKey.Fast.Work

namespace LeanKey.Fast

def matchesDemo (s : Buf) (index : UInt32) : Bool :=
  if more : index < 36 then
    if load s (500 + index) = (160 + index).toUInt8 then matchesDemo s (index + 1)
    else false
  else true
termination_by (36 : UInt32).toNat - index.toNat
decreasing_by exact put_dec more

def demoTicket (s : Buf) (length pressed charged : UInt32) : UInt32 :=
  if length = 36 ∧ pressed = 1 ∧ charged < 340000 then
    if matchesDemo s 0 then charged + 1 else 0
  else 0

end LeanKey.Fast
