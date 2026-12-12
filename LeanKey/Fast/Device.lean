import LeanKey.Fast.Demo
import LeanKey.Fast.Journal

namespace LeanKey.Fast

open Journal

def prepareDemo (s : Buf) (length pressed left right : UInt32) : UInt32 :=
  demoTicket s length pressed (recover left right)

def completeDemo (s : Buf) (length pressed left right readLeft readRight : UInt32) : Buf :=
  let persisted := acknowledge standardLimit left right readLeft readRight
  finishDemo s length pressed (recover left right) persisted

end LeanKey.Fast
