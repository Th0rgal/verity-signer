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

structure PublicBuf where
  data : ByteArray
  size_eq : data.size = 72

@[inline] def publicSource (index : UInt32) : UInt32 :=
  if index < 18 then 432 + index else 464 + index

theorem publicBound (snapshot : PublicBuf) (index : UInt32) (more : index < 72) :
    index.toUSize.toNat < snapshot.data.size := by
  rw [snapshot.size_eq, UInt32.toNat_toUSize]
  exact UInt32.lt_iff_toNat_lt.mp more

def captureLoop (s : Buf) (snapshot : PublicBuf) (index : UInt32) : PublicBuf :=
  if more : index < 72 then
    let updated := snapshot.data.uset index.toUSize (load s (publicSource index)) (publicBound snapshot index more)
    captureLoop s ⟨updated, by rw [size_uset, snapshot.size_eq]⟩ (index + 1)
  else snapshot
termination_by (72 : UInt32).toNat - index.toNat
decreasing_by exact put_dec more

def capturePublic (s : Buf) (snapshot : PublicBuf) : PublicBuf := captureLoop s snapshot 0

def matchFixed (s : Buf) (snapshot : PublicBuf) (index : UInt32) : Bool :=
  if more : index < 72 then
    if load s (publicSource index) = snapshot.data.uget index.toUSize (publicBound snapshot index more) then
      matchFixed s snapshot (index + 1)
    else false
  else true
termination_by (72 : UInt32).toNat - index.toNat
decreasing_by exact put_dec more

def prepareFixed (s : Buf) (snapshot : PublicBuf) : Buf :=
  if matchFixed s snapshot 0 then prepareVerify s else refuseDemo s

end LeanKey.Fast
