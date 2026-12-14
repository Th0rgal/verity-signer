import LeanKey.Fast.VerifyWots
import LeanKey.Fast.VerifyPath

namespace LeanKey.Fast

def verifyLayerF (s : Buf) (layer tree leaf src height : UInt32) : Buf :=
  if load s 646 ≠ 0 then s else
    let mid := verifyWotsF s layer tree leaf src
    if load mid 646 ≠ 0 then mid else verifyPathF mid layer tree leaf (src + 652) height

def matchRoot (s : Buf) (index : UInt32) : Bool :=
  if more : index < 18 then
    if load s (610 + index) = load s (482 + index) then matchRoot s (index + 1) else false
  else true
termination_by (18 : UInt32).toNat - index.toNat
decreasing_by exact put_dec more

def verifyLayersF (s : Buf) (index : UInt32) : Bool :=
  let first := verifyLayerF s 0 (index >>> 5) (index &&& 31) 26186 5
  let second := verifyLayerF first 1 ((index >>> 5) >>> 5) ((index >>> 5) &&& 31) 26928 5
  let last := verifyLayerF second 2 0 (index >>> 10) 27670 18
  if load last 646 = 0 then matchRoot last 0 else false

end LeanKey.Fast
