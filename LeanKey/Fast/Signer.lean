import LeanKey.Fast.Fors
import LeanKey.Fast.Wots

namespace LeanKey.Fast

private def leavesF (s : Buf) (layer tree base count index : UInt32) : Buf :=
  if more : index < count then
    let s := wotsPkF s layer tree index (base + 18 * index)
    leavesF s layer tree base count (index + 1)
  else s
termination_by count.toNat - index.toNat
decreasing_by exact put_dec more

private def parentsF (s : Buf) (base width index : UInt32) : Buf :=
  if more : index < width then
    let s := copy (put32 s 736 index) (base + 36 * index) 740 36
    let s := hashAt s 700 76 (base + 36 * width + 18 * index)
    parentsF s base width (index + 1)
  else s
termination_by width.toNat - index.toNat
decreasing_by exact put_dec more

private def levelsF (s : Buf) (layer tree base width height level : UInt32) : Buf :=
  if more : level < height then
    let s := address s layer tree 2 0 (level + 1) 0
    let s := parentsF s base (width >>> 1) 0
    levelsF s layer tree (base + 18 * width) (width >>> 1) height (level + 1)
  else copy s base 610 18
termination_by height.toNat - level.toNat
decreasing_by exact put_dec more

private def pathF (s : Buf) (base width leaf dst height level : UInt32) : Buf :=
  if more : level < height then
    let s := copy s (base + 18 * (leaf ^^^ 1)) dst 18
    pathF s (base + 18 * width) (width >>> 1) (leaf >>> 1) (dst + 18) height (level + 1)
  else s
termination_by height.toNat - level.toNat
decreasing_by exact put_dec more

private def extendRoot (s : Buf) (index : UInt32) : Buf :=
  if more : index < 8 then
    let s := address s 2 0 2 0 (11 + index) 0
    let s := copy (copy s 610 740 18) (3900 + 18 * index) 758 18
    extendRoot (hashAt s 700 76 610) (index + 1)
  else copy s 610 482 18
termination_by (8 : UInt32).toNat - index.toNat
decreasing_by exact put_dec more

def keygenF (s : Buf) : Buf :=
  let s := address (store s 646 0) 0 0 9 0 0 0
  let s := put32 (put32 s 700 0x6c65616e) 704 0x53504849
  let s := put32 (put32 s 708 0x4e435300) 712 0
  let s := store (store s 716 0) 717 10
  let s := shakeAt (copy s 400 740 32) 700 72 432 50
  let s := leavesF s 2 0 28648 1024 0
  let s := levelsF s 2 0 28648 1024 10 0
  let s := address s 2 0 8 0 0 0
  extendRoot (shakeAt (copy s 400 740 32) 700 72 3900 144) 0

private def contextF (s : Buf) : Buf :=
  let s := put32 (put32 s 536 0x00286c65) 540 0x616e5350
  let s := put32 (put32 s 544 0x48494e43) 548 0x533a6e31
  let s := put32 (put32 s 552 0x383a6835) 556 0x2e352e31
  let s := put32 (put32 s 560 0x383a6b31) 564 0x36613130
  let s := put32 (put32 s 568 0x77313676) 572 0x33365433
  store (store s 576 0x34) 577 0x30

private def incrementR (s : Buf) (index : UInt32) : Buf :=
  if more : index < 18 then
    let off := 717 - index
    let value := load s off + 1
    let s := store s off value
    if value = 0 then incrementR s (index + 1) else s
  else s
termination_by (18 : UInt32).toNat - index.toNat
decreasing_by exact put_dec more

def indexF (s : Buf) : UInt32 :=
  let high := (load s 598).toUInt32 &&& 127
  let mid := (high <<< 8) ||| (load s 599).toUInt32
  let low := (mid <<< 8) ||| (load s 600).toUInt32
  (low <<< 5) ||| ((load s 601).toUInt32 &&& 31)

private def selectF (s : Buf) (attempt : UInt32) : Buf :=
  let s := digestAt s 700 132 578
  if indexF s < 1048576 then copy s 700 23000 18
  else if more : attempt < 0xffffffff then selectF (incrementR s 0) (attempt + 1)
  else store s 646 1
termination_by (0xffffffff : UInt32).toNat - attempt.toNat
decreasing_by exact put_dec more

def randomizerF (s : Buf) : Buf :=
  let s := copy (copy (contextF s) 450 700 32) 432 732 18
  let s := copy (copy s 536 750 42) 500 792 36
  let s := hashAt s 700 128 700
  let s := copy (copy s 432 718 18) 482 736 18
  selectF (copy (copy s 536 754 42) 500 796 36) 0

private def lowerF (s : Buf) (layer index dst : UInt32) : Buf :=
  let leaf := index &&& 31
  let tree := index >>> 5
  let s := wotsSignF s layer tree leaf dst
  if load s 646 ≠ 0 then s else
    let s := leavesF s layer tree 4096 32 0
    let s := levelsF s layer tree 4096 32 5 0
    pathF s 4096 32 leaf (dst + 652) 5 0

def signF (s : Buf) : Buf :=
  let s := randomizerF s
  if load s 646 ≠ 0 then s else
    let index := indexF s
    let s := forsSignF s (index >>> 5) (index &&& 31)
    let s := lowerF s 0 index 26186
    if load s 646 ≠ 0 then s else
      let s := lowerF s 1 (index >>> 5) 26928
      if load s 646 ≠ 0 then s else
        let leaf := index >>> 10
        let s := wotsSignF s 2 0 leaf 27670
        if load s 646 ≠ 0 then s else
          let s := pathF s 28648 1024 leaf 28322 10 0
          copy s 3900 28502 144

end LeanKey.Fast
