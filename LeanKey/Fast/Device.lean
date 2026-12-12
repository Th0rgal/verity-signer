import LeanKey.Fast.Demo
import LeanKey.Fast.Journal

namespace LeanKey.Fast

open Journal

def prepareDemo (s : Buf) (length pressed left right : UInt32) : UInt32 :=
  if coherent left right then demoTicket s length pressed (recover left right) else 0

def completeDemo (s : Buf) (length pressed left right readLeft readRight : UInt32) : Buf :=
  if coherent left right then
    let persisted := acknowledge standardLimit left right readLeft readRight
    finishDemo s length pressed (recover left right) persisted
  else refuseDemo s

end LeanKey.Fast
