set_option autoImplicit false

namespace LeanKey.Fast.WordLanes

def chiWord (current next last : UInt32) : UInt32 :=
  current ^^^ ((next ^^^ 0xffffffff) &&& last)

def parityWord (first second third fourth fifth : UInt32) : UInt32 :=
  first ^^^ second ^^^ third ^^^ fourth ^^^ fifth

end LeanKey.Fast.WordLanes
