namespace LeanKey.Fast.Journal

def standardLimit : UInt32 := 340000

def demoWord (slot ticket index : UInt32) : UInt32 :=
  if index = 0 then 0x4c4b1a00 + slot else
  if index = 1 then standardLimit else
  if index = 2 then 0xe32e9144 else
  if index = 3 then 0xb13743d2 else
  if index = 4 then 0x724a6a5f else
  if index = 5 then 0x0a66a7f5 else
  if index = 6 then ticket else ticket ^^^ 0xffffffff

def decodeDemo (slot header limit key0 key1 key2 key3 ticket check : UInt32) : UInt32 :=
  if slot < 2 ∧ ticket ≤ standardLimit ∧ header = demoWord slot ticket 0 ∧
      limit = demoWord slot ticket 1 ∧ key0 = demoWord slot ticket 2 ∧ key1 = demoWord slot ticket 3 ∧
      key2 = demoWord slot ticket 4 ∧ key3 = demoWord slot ticket 5 ∧ check = demoWord slot ticket 7
  then ticket else 0xffffffff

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
