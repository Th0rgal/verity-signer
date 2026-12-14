import LeanKey.Fast.Demo

namespace LeanKey.Fast

def prepareVerify (s : Buf) : Buf :=
  if load s 646 ≠ 0 then refuseDemo s else
    let s := wipeLoop s 0 432
    let s := wipeLoop s 450 482
    let s := wipeLoop s 536 23000
    wipeLoop s 28646 65536

end LeanKey.Fast
