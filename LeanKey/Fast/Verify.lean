import LeanKey.Fast.Demo

namespace LeanKey.Fast

def prepareVerify (s : Buf) : Buf :=
  if load s 646 ≠ 0 then refuseDemo s else
    let s := wipeLoop s 0 432
    let s := wipeLoop s 450 482
    let s := wipeLoop s 536 23000
    wipeLoop s 28646 65536

def matchPublic (s : Buf) (snapshot : ByteArray) (index : UInt32) : Bool :=
  if more : index < 72 then
    let offset := if index < 18 then 432 + index else 464 + index
    if load s offset = snapshot.data.getD index.toNat 0 then matchPublic s snapshot (index + 1)
    else false
  else true
termination_by (72 : UInt32).toNat - index.toNat
decreasing_by exact put_dec more

def prepareBound (s : Buf) (snapshot : ByteArray) : Buf :=
  if snapshot.size = 72 then
    if matchPublic s snapshot 0 then prepareVerify s else refuseDemo s
  else refuseDemo s

end LeanKey.Fast
