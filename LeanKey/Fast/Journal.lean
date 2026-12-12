namespace LeanKey.Fast.Journal

def standardLimit : UInt32 := 340000

def coherent (left right : UInt32) : Bool :=
  left ≤ standardLimit && right ≤ standardLimit &&
    ((left = 0 && right = 0) || left + 1 = right || right + 1 = left)

def recover (left right : UInt32) : UInt32 :=
  if left < right then right else left

def target (left right : UInt32) : UInt32 :=
  if left ≤ right then 0 else 1

def propose (limit left right : UInt32) : UInt32 :=
  let charged := recover left right
  if charged < limit then charged + 1 else 0

def acknowledge (limit left right readLeft readRight : UInt32) : UInt32 :=
  let ticket := propose limit left right
  if target left right = 0 then
    if readLeft = ticket ∧ readRight = right then ticket else 0
  else if readLeft = left ∧ readRight = ticket then ticket else 0

end LeanKey.Fast.Journal
