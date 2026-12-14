set_option autoImplicit false

namespace LeanKey.Fast.WordLanes

def chiWord (current next last : UInt32) : UInt32 :=
  current ^^^ ((next ^^^ 0xffffffff) &&& last)

def parityWord (first second third fourth fifth : UInt32) : UInt32 :=
  first ^^^ second ^^^ third ^^^ fourth ^^^ fifth

def thetaWord (current previous next opposite : UInt32) : UInt32 :=
  current ^^^ previous ^^^ ((next <<< 1) ||| (opposite >>> 31))

end LeanKey.Fast.WordLanes
