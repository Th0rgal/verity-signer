import LeanKey.Fast.Signer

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

def refuseDemo (s : Buf) : Buf := store (wipeLoop s 0 65536) 646 1

def finishDemo (s : Buf) (length pressed charged persisted : UInt32) : Buf :=
  let ticket := demoTicket s length pressed charged
  if ticket ≠ 0 ∧ persisted = ticket then
    let keyed := keygenF s
    if load keyed 646 ≠ 0 then refuseDemo keyed else
      let signed := signF keyed
      if load signed 646 ≠ 0 then refuseDemo signed else sealReply signed
  else refuseDemo s

end LeanKey.Fast
