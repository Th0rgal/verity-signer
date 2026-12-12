import LeanKey.Fast.Work

namespace LeanKey.Fast

private def forsIndex (s : Buf) (column : UInt32) : UInt32 :=
  let bit := 10 * column
  let off := (bit >>> 3) + 578
  let window := (load s off).toUInt32 <<< 8 ||| (load s (off + 1)).toUInt32
  (window >>> (6 - (bit &&& 7))) &&& 1023

private def forsLevel (s : Buf) (base width stride pos : UInt32) : Buf :=
  if h : pos < width then
    let s := put32 s 736 (base + pos)
    let s := copy s (4096 + stride * pos) 740 stride
    let s := hashAt s 700 (40 + stride) (4096 + 18 * pos)
    forsLevel s base width stride (pos + 1)
  else s
termination_by width.toNat - pos.toNat
decreasing_by exact put_dec h

private def forsPath (s : Buf) (column selected sigOff height : UInt32) : Buf :=
  if h : height < 10 then
    let sibling := (selected >>> height) ^^^ 1
    let s := copy s (4096 + 18 * sibling) (sigOff + 18 * (height + 1)) 18
    let width := 512 >>> height
    let s := put32 s 732 (height + 1)
    let s := forsLevel s (column * width) width 36 0
    forsPath s column selected sigOff (height + 1)
  else copy s 4096 (22528 + 18 * column) 18
termination_by (10 : UInt32).toNat - height.toNat
decreasing_by exact put_dec h

private def forsTrees (s : Buf) (tree leaf column : UInt32) : Buf :=
  if h : column < 16 then
    let selected := forsIndex s column
    let sigOff := 23018 + 198 * column
    let base := column * 1024
    let s := address s 0 tree 6 leaf 0 base
    let s := copy s 400 740 32
    let s := shakeAt s 700 72 4096 18432
    let s := copy s (4096 + 18 * selected) sigOff 18
    let s := address s 0 tree 3 leaf 0 base
    let s := forsLevel s base 1024 18 0
    let s := forsPath s column selected sigOff 0
    forsTrees s tree leaf (column + 1)
  else s
termination_by (16 : UInt32).toNat - column.toNat
decreasing_by exact put_dec h

def forsSignF (s : Buf) (tree leaf : UInt32) : Buf :=
  let s := forsTrees s tree leaf 0
  let s := address s 0 tree 4 leaf 0 0
  let s := copy s 22528 740 288
  hashAt s 700 328 610

end LeanKey.Fast
