import LeanKey.Fast.Chain

namespace LeanKey.Fast

@[inline] def load (s : Buf) (off : UInt32) : UInt8 :=
  if bound : off < 65536 then
    s.data.uget off.toUSize (in_arena (UInt32.lt_iff_toNat_lt.mp bound) s)
  else 0

@[inline] def store (s : Buf) (off : UInt32) (value : UInt8) : Buf :=
  if bound : off < 65536 then setB s off value (UInt32.lt_iff_toNat_lt.mp bound)
  else setB s 646 1 (by decide)

def copyLoop (s : Buf) (src dst len index : UInt32) : Buf :=
  if more : index < len then
    copyLoop (store s (dst + index) (load s (src + index))) src dst len (index + 1)
  else s
termination_by len.toNat - index.toNat
decreasing_by exact put_dec more

def copy (s : Buf) (src dst len : UInt32) : Buf :=
  if src ≤ 65536 && dst ≤ 65536 && len ≤ 65536 - src && len ≤ 65536 - dst then
    copyLoop s src dst len 0
  else store s 646 1

def put32 (s : Buf) (off value : UInt32) : Buf :=
  let s := store s off (value >>> 24).toUInt8
  let s := store s (off + 1) (value >>> 16).toUInt8
  let s := store s (off + 2) (value >>> 8).toUInt8
  store s (off + 3) value.toUInt8

def address (s : Buf) (layer tree kind leaf word2 word3 : UInt32) : Buf :=
  let s := copy s 432 700 18
  let s := store s 718 layer.toUInt8
  let s := put32 s 719 0
  let s := put32 s 723 tree
  let s := store s 727 kind.toUInt8
  let s := put32 s 728 leaf
  let s := put32 s 732 word2
  put32 s 736 word3

private theorem fitsWork {off len : UInt32} (small : off ≤ 65536)
    (fits : len ≤ 65536 - off) : off.toNat + len.toNat ≤ arena := by
  have limit := UInt32.le_iff_toNat_le.mp small
  have size := UInt32.le_iff_toNat_le.mp fits
  rw [UInt32.toNat_sub_of_le _ _ small] at size
  unfold arena
  simp at *
  omega

def hashWork (s : Buf) (dom : UInt8) (src len dst count : UInt32) : Buf :=
  if valid : 400 ≤ src ∧ src ≤ 65536 ∧ len ≤ 65536 - src ∧
      400 ≤ dst ∧ dst ≤ 65536 ∧ count ≤ 65536 - dst then
    let input := Region.mk' src len (UInt32.le_iff_toNat_le.mp valid.1)
      (fitsWork valid.2.1 valid.2.2.1)
    let output := Region.mk' dst count (UInt32.le_iff_toNat_le.mp valid.2.2.2.1)
      (fitsWork valid.2.2.2.2.1 valid.2.2.2.2.2)
    sponge dom input output s
  else store s 646 1

@[inline] def hashAt (s : Buf) (src len dst : UInt32) : Buf := hashWork s 1 src len dst 18
@[inline] def digestAt (s : Buf) (src len dst : UInt32) : Buf := hashWork s 1 src len dst 32
@[inline] def shakeAt (s : Buf) (src len dst count : UInt32) : Buf := hashWork s 31 src len dst count

def wipeLoop (s : Buf) (index stop : UInt32) : Buf :=
  if more : index < stop then wipeLoop (store s index 0) (index + 1) stop else s
termination_by stop.toNat - index.toNat
decreasing_by exact put_dec more

def replySize (s : Buf) : UInt32 := if load s 646 = 0 then 5646 else 0

def sealReply (s : Buf) : Buf :=
  let stop := 23000 + replySize s
  wipeLoop (wipeLoop s 0 23000) stop 65536

end LeanKey.Fast
