import LeanKey.Fast.Work

namespace LeanKey.Fast

def verifyPathParent (s : Buf) (layer tree level number left right : UInt32) : Buf :=
  let header := address s layer tree 2 0 level number
  let pair := copy (copy header left 740 18) right 758 18
  hashAt pair 700 76 610

def verifyPathNext (s : Buf) (layer tree leaf path level : UInt32) : Buf :=
  let parent := leaf >>> (level + 1)
  if (leaf >>> level) &&& 1 = 0 then
    verifyPathParent s layer tree (level + 1) parent 610 path
  else verifyPathParent s layer tree (level + 1) parent path 610

def verifyPathLoop (s : Buf) (layer tree leaf path height level : UInt32) : Buf :=
  if more : level < height then
    let mid := verifyPathNext s layer tree leaf path level
    verifyPathLoop mid layer tree leaf (path + 18) height (level + 1)
  else s
termination_by height.toNat - level.toNat
decreasing_by exact put_dec more

def verifyPathF (s : Buf) (layer tree leaf path height : UInt32) : Buf :=
  verifyPathLoop s layer tree leaf path height 0

end LeanKey.Fast
