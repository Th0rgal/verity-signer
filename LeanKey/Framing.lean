import LeanKey.Params

namespace LeanKey

def parseRequest (frame : Bytes) : Option Bytes :=
  if frame.length = MSG_LEN then some frame else none

def frameSignature (sig : Bytes) : Option Bytes :=
  if sig.length = SIG then some sig else none

end LeanKey
