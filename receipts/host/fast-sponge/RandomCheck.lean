import LeanKey.Keccak
import LeanKey.Fast.Sponge
open LeanKey
instance : Inhabited Fast.Buf := ⟨⟨⟨(List.replicate 4096 0).toArray⟩, by simp only [ByteArray.size, List.size_toArray, List.length_replicate]⟩⟩
instance : Inhabited Fast.Region := ⟨Fast.Region.mk' 400 0 (by decide) (by decide)⟩
def mkBuf (msg : List UInt8) : Fast.Buf :=
  let d : ByteArray := ⟨(List.replicate 400 0 ++ msg ++ List.replicate (4096 - 400 - msg.length) 0).toArray⟩
  if h : d.size = 4096 then ⟨d, h⟩ else panic! "size"
def region (off len : Nat) : Fast.Region :=
  if h : 400 ≤ off ∧ off + len ≤ 4096 ∧ off < 2^32 ∧ len < 2^32 then
    Fast.Region.mk' off.toUInt32 len.toUInt32 (by simp; omega) (by simp [Fast.arena]; omega) else panic! "region"
def rnd (seed i : Nat) : UInt8 := ((seed * 2654435761 + i * 40503 + (i * i) % 251) % 256).toUInt8
def main : IO UInt32 := do
  let mut bad := 0
  let mut n := 0
  for len in [0, 1, 17, 135, 136, 137, 271, 272, 273, 500, 1000, 1500] do
    for outLen in [18, 32, 136, 137, 300, 504] do
      let msg := (List.range len).map (rnd (len + outLen))
      let src := region 400 len
      let dst := region 2000 outLen
      let s := Fast.sponge Keccak.shakePadFirst src dst (mkBuf msg)
      let got := (List.range outLen).map fun j => s.data.get! (2000 + j)
      n := n + 1
      if got != Keccak.shake256 msg outLen then bad := bad + 1
      if outLen == 32 then
        let s := Fast.sponge Keccak.padFirst src dst (mkBuf msg)
        let got := (List.range 32).map fun j => s.data.get! (2000 + j)
        n := n + 1
        if got != Keccak.digestBytes (Keccak.keccak256 msg) then bad := bad + 1
  IO.println s!"mismatches: {bad} / {n}"
  return (if bad = 0 then 0 else 1)
