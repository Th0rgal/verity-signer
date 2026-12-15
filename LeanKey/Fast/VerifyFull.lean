import LeanKey.Fast.VerifyDigest
import LeanKey.Fast.VerifyFors
import LeanKey.Fast.VerifyLayers

namespace LeanKey.Fast

def verifyFullF (s : Buf) : Bool :=
  if load s 646 ≠ 0 then false else
    let hashed := verifyDigestF s
    let index := indexF hashed
    let mid := verifyForsF hashed (index >>> 5) (index &&& 31)
    verifyLayersF mid index

end LeanKey.Fast
