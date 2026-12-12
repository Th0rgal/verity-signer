import LeanKey.Fast.Work

namespace LeanKey.Fast

private def wotsRegion : Region := Region.mk' 700 58 (by decide) (by decide)

private def digitSum (s : Buf) (pos total : UInt32) : UInt32 :=
  if h : pos < 18 then
    let byte := (load s (3100 + pos)).toUInt32
    digitSum s (pos + 1) (total + (byte >>> 4) + (byte &&& 15))
  else total
termination_by (18 : UInt32).toNat - pos.toNat
decreasing_by exact put_dec h

private def wotsChains (s : Buf) (signing : Bool) (index : UInt32) : Buf :=
  if h : index < 36 then
    let stop := if signing then
        let byte := (load s (3100 + index / 2)).toUInt32
        if index % 2 = 0 then byte >>> 4 else byte &&& 15
      else 15
    let slot := 3240 + 18 * index
    let s := put32 s 732 index
    let s := chainF wotsRegion (by decide) (copy s slot 740 18) 0 stop
    wotsChains (copy s 740 slot 18) signing (index + 1)
  else s
termination_by (36 : UInt32).toNat - index.toNat
decreasing_by exact put_dec h

private def wotsValues (s : Buf) (layer tree leaf : UInt32) (signing : Bool) : Buf :=
  let s := address s layer tree 5 leaf 0 0
  let s := shakeAt (copy s 400 740 32) 700 72 3240 648
  wotsChains (address s layer tree 0 leaf 0 0) signing 0

def wotsPkF (s : Buf) (layer tree leaf dst : UInt32) : Buf :=
  let s := wotsValues s layer tree leaf false
  let s := address s layer tree 1 leaf 0 0
  hashAt (copy s 700 3200 40) 3200 688 dst

private def tryCounter (s : Buf) (layer tree leaf dst counter : UInt32) : Buf :=
  let s := digestAt (put32 s 758 counter) 700 62 3100
  if digitSum s 0 0 = 340 then
    let s := wotsValues s layer tree leaf true
    copy (put32 s 3236 counter) 3236 dst 652
  else if h : counter < 0xffffffff then
    tryCounter s layer tree leaf dst (counter + 1)
  else store s 646 1
termination_by (0xffffffff : UInt32).toNat - counter.toNat
decreasing_by exact put_dec h

def wotsSignF (s : Buf) (layer tree leaf dst : UInt32) : Buf :=
  let s := address s layer tree 7 leaf 0 0
  tryCounter (copy s 610 740 18) layer tree leaf dst 0

end LeanKey.Fast
