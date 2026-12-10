namespace K
/-- lane i of a 200-byte state, little-endian. -/
@[inline] def ld (s : ByteArray) (i : UInt32) : UInt64 :=
  let o := (8 * i).toUSize
  (s.uget o sorry).toUInt64 ||| ((s.uget (o+1) sorry).toUInt64 <<< 8) |||
  ((s.uget (o+2) sorry).toUInt64 <<< 16) ||| ((s.uget (o+3) sorry).toUInt64 <<< 24) |||
  ((s.uget (o+4) sorry).toUInt64 <<< 32) ||| ((s.uget (o+5) sorry).toUInt64 <<< 40) |||
  ((s.uget (o+6) sorry).toUInt64 <<< 48) ||| ((s.uget (o+7) sorry).toUInt64 <<< 56)
@[inline] def st (s : ByteArray) (i : UInt32) (v : UInt64) : ByteArray :=
  let o := (8 * i).toUSize
  let s := s.uset o v.toUInt8 sorry
  let s := s.uset (o+1) (v >>> 8).toUInt8 sorry
  let s := s.uset (o+2) (v >>> 16).toUInt8 sorry
  let s := s.uset (o+3) (v >>> 24).toUInt8 sorry
  let s := s.uset (o+4) (v >>> 32).toUInt8 sorry
  let s := s.uset (o+5) (v >>> 40).toUInt8 sorry
  let s := s.uset (o+6) (v >>> 48).toUInt8 sorry
  s.uset (o+7) (v >>> 56).toUInt8 sorry
@[inline] def rot (x : UInt64) (n : UInt64) : UInt64 := if n = 0 then x else (x <<< n) ||| (x >>> (64 - n))
def rc (r : UInt32) : UInt64 :=
  match r with
  | 0 => 0x0000000000000001 | 1 => 0x0000000000008082 | 2 => 0x800000000000808A | 3 => 0x8000000080008000
  | 4 => 0x000000000000808B | 5 => 0x0000000080000001 | 6 => 0x8000000080008081 | 7 => 0x8000000000008009
  | 8 => 0x000000000000008A | 9 => 0x0000000000000088 | 10 => 0x0000000080008009 | 11 => 0x000000008000000A
  | 12 => 0x000000008000808B | 13 => 0x800000000000008B | 14 => 0x8000000000008089 | 15 => 0x8000000000008003
  | 16 => 0x8000000000008002 | 17 => 0x8000000000000080 | 18 => 0x000000000000800A | 19 => 0x800000008000000A
  | 20 => 0x8000000080008081 | 21 => 0x8000000000008080 | 22 => 0x0000000080000001 | _ => 0x8000000080008008
def rho (i : UInt32) : UInt64 :=
  match i with
  | 0 => 0 | 1 => 1 | 2 => 62 | 3 => 28 | 4 => 27 | 5 => 36 | 6 => 44 | 7 => 6 | 8 => 55 | 9 => 20
  | 10 => 3 | 11 => 10 | 12 => 43 | 13 => 25 | 14 => 39 | 15 => 41 | 16 => 45 | 17 => 15 | 18 => 21
  | 19 => 8 | 20 => 18 | 21 => 2 | 22 => 61 | 23 => 56 | _ => 14
@[inline] def piDst (i : UInt32) : UInt32 := i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)
/-- theta + rho + pi from state `a` into scratch `b` (bytes 200..399 of the same buffer). -/
def thetaRhoPi (s : ByteArray) (i : UInt32) : ByteArray :=
  if i ≥ 25 then s else
    let x := i % 5
    let c := fun (x : UInt32) => ld s x ^^^ ld s (x+5) ^^^ ld s (x+10) ^^^ ld s (x+15) ^^^ ld s (x+20)
    let v := ld s i ^^^ c ((x + 4) % 5) ^^^ rot (c ((x + 1) % 5)) 1
    thetaRhoPi (st s (25 + piDst i) (rot v (rho i))) (i + 1)
termination_by 25 - i.toNat
decreasing_by sorry
def chi (s : ByteArray) (i : UInt32) : ByteArray :=
  if i ≥ 25 then s else
    let y := i - i % 5
    let v := ld s (25 + i) ^^^ (~~~ ld s (25 + y + (i + 1) % 5) &&& ld s (25 + y + (i + 2) % 5))
    chi (st s i v) (i + 1)
termination_by 25 - i.toNat
decreasing_by sorry
def rounds (s : ByteArray) (r : UInt32) : ByteArray :=
  if r ≥ 24 then s else
    let s := chi (thetaRhoPi s 0) 0
    rounds (st s 0 (ld s 0 ^^^ rc r)) (r + 1)
termination_by 24 - r.toNat
decreasing_by sorry
def keccakF (s : ByteArray) : ByteArray := rounds s 0
end K
