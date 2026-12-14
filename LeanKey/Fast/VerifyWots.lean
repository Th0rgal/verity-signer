import LeanKey.Fast.Wots

namespace LeanKey.Fast

def verifyDigitsF (s : Buf) (layer tree leaf src : UInt32) : Buf :=
  let header := address s layer tree 7 leaf 0 0
  digestAt (copy (copy header 610 740 18) src 758 4) 700 62 3100

def verifyChains (s : Buf) (index : UInt32) : Buf :=
  if more : index < 36 then
    let byte := (load s (3100 + index / 2)).toUInt32
    let start := if index % 2 = 0 then byte >>> 4 else byte &&& 15
    let slot := 3240 + 18 * index
    let staged := copy (put32 s 732 index) slot 740 18
    let hashed := chainF wotsRegion (by decide) staged start 15
    verifyChains (copy hashed 740 slot 18) (index + 1)
  else s
termination_by (36 : UInt32).toNat - index.toNat
decreasing_by exact put_dec more

def finishWotsF (s : Buf) (layer tree leaf src : UInt32) : Buf :=
  let slots := copy s (src + 4) 3240 648
  let ends := verifyChains (address slots layer tree 0 leaf 0 0) 0
  let header := address ends layer tree 1 leaf 0 0
  hashAt (copy header 700 3200 40) 3200 688 610

def verifyWotsF (s : Buf) (layer tree leaf src : UInt32) : Buf :=
  let hashed := verifyDigitsF s layer tree leaf src
  if digitSum hashed 0 0 = 340 then finishWotsF hashed layer tree leaf src
  else store hashed 646 1

end LeanKey.Fast
