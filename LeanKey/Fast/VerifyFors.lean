import LeanKey.Fast.Fors

namespace LeanKey.Fast

def verifyForsLeaf (s : Buf) (tree leaf number opening : UInt32) : Buf :=
  let header := address s 0 tree 3 leaf 0 number
  hashAt (copy header opening 740 18) 700 58 4096

def verifyForsParent (s : Buf) (tree leaf level number left right : UInt32) : Buf :=
  let header := address s 0 tree 3 leaf level number
  let pair := copy (copy header left 740 18) right 758 18
  hashAt pair 700 76 4096

def verifyForsPath (s : Buf) (tree leaf selected number path height : UInt32) : Buf :=
  if more : height < 10 then
    let parent := number >>> (height + 1)
    let next := if (selected >>> height) &&& 1 = 0 then
        verifyForsParent s tree leaf (height + 1) parent 4096 path
      else verifyForsParent s tree leaf (height + 1) parent path 4096
    verifyForsPath next tree leaf selected number (path + 18) (height + 1)
  else s
termination_by (10 : UInt32).toNat - height.toNat
decreasing_by exact put_dec more

def verifyForsColumn (s : Buf) (tree leaf column : UInt32) : Buf :=
  let selected := forsIndex s column
  let number := column * 1024 + selected
  let opening := 23018 + 198 * column
  let start := verifyForsLeaf s tree leaf number opening
  verifyForsPath start tree leaf selected number (opening + 18) 0

def verifyForsRoots (s : Buf) (tree leaf column : UInt32) : Buf :=
  if more : column < 16 then
    let mid := verifyForsColumn s tree leaf column
    let saved := copy mid 4096 (22528 + 18 * column) 18
    verifyForsRoots saved tree leaf (column + 1)
  else s
termination_by (16 : UInt32).toNat - column.toNat
decreasing_by exact put_dec more

def verifyForsF (s : Buf) (tree leaf : UInt32) : Buf :=
  let mid := verifyForsRoots s tree leaf 0
  let tagged := address mid 0 tree 4 leaf 0 0
  hashAt (copy tagged 22528 740 288) 700 328 610

end LeanKey.Fast
