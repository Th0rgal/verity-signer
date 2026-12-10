import LeanKey.Keccak
import LeanKey.Fast.Permute
open LeanKey
instance : Inhabited Fast.Buf := ⟨⟨⟨(List.replicate 400 0).toArray⟩, by simp only [ByteArray.size, List.size_toArray, List.length_replicate]⟩⟩
def toBuf (a : Keccak.KeccakState) : Fast.Buf :=
  let d : ByteArray := ⟨((List.range 25).flatMap (fun i => Keccak.wordBytes (Keccak.lane a i)) ++ List.replicate 200 0).toArray⟩
  if h : d.size = 400 then ⟨d, h⟩ else panic! "size"
def fromBuf (s : Fast.Buf) : List UInt64 := (List.range 25).map fun i =>
  (List.range 8).foldl (fun acc k => acc ||| ((s.data.get! (8*i+k)).toUInt64 <<< (8*k).toUInt64)) 0
def mkState (seed : UInt64) : Keccak.KeccakState := Vector.ofFn fun i => seed * (0x9E3779B97F4A7C15 : UInt64) + (i.val.toUInt64 * (0xD1B54A32D192ED03 : UInt64)) ^^^ (seed <<< 13)
def main : IO UInt32 := do
  let mut bad := 0
  for seed in [0:200] do
    let a := mkState seed.toUInt64
    if fromBuf (Fast.permute (toBuf a)) != (Keccak.keccakF1600 a).toList then bad := bad + 1
  IO.println s!"mismatches: {bad} / 200"
  return (if bad = 0 then 0 else 1)
