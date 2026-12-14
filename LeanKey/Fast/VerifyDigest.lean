import LeanKey.Fast.Verify

namespace LeanKey.Fast

def stageVerifyDigest (s : Buf) : Buf :=
  let staged := copy (contextF s) 23000 700 18
  let keyed := copy (copy staged 432 718 18) 482 736 18
  copy (copy keyed 536 754 42) 500 796 36

def verifyDigestF (s : Buf) : Buf := digestAt (stageVerifyDigest s) 700 132 578

end LeanKey.Fast
