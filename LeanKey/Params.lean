/-
  LeanKey.Params: Parameterized leanSPHINCS family configuration.

  Kept fully parametric so experimental profiles (`leanSphincsS`, `leanSphincs`,
  `leanSphincsF`, `leanSphincsLayered`) run on Baochip-1x silicon now and swap
  cleanly for final Ethereum Foundation constants without structural rewrites.
-/

namespace LeanKey

/-- Address / tweak encoding style across SPHINCS- and leanSPHINCS families. -/
inductive TweakLayout where
  /-- `keccak256(P || tweak16 || payload)` truncated to `n` bytes (`leanSphincs` / `-s` / `-f`). -/
  | lean16
  /-- EthLib PR #152 layered 16-byte address `lo || hi || type+step || layer || tree || 0^3`. -/
  | ethLibLayered16
  /-- FIPS 205 section 4.2 32-byte uncompressed ADRS (`C7` / `C13` / `SLH-DSA-Keccak`). -/
  | fips32
  deriving DecidableEq, Repr

/-- Message-digest extraction layout (`leanSphincs-S-keccak.md` section 5 vs `leanSphincs-keccak.md`). -/
inductive DigestLayout where
  /-- Single `keccak256` call (`hi = 0`), FORS indices in words 0..2, leaf index in word 3 (`leanSphincs-s` / `-f`). -/
  | oneCall
  /-- Upstream two-call `keccak256` (`hi = 0, 1`), leaf index in call 0 word 2 (`leanSphincs`). -/
  | upstreamTwoCall
  deriving DecidableEq, Repr

/-- Parameter set for a stateless / RRAM-cached hash-based signature instance. -/
structure Params where
  /-- Hash and secret element width in bytes (`16` for 128-bit security). -/
  n : Nat
  /-- Total hypertree height (`26` for `leanSphincs*`). -/
  h : Nat
  /-- Number of hypertree layers (`1` for single-tree `leanSphincs*`, `3` for layered). -/
  d : Nat
  /-- Height of each FORS tree. -/
  a : Nat
  /-- Number of FORS trees. -/
  k : Nat
  /-- Winternitz base (`w = 4` gives base-4 digits in `0..3`). -/
  w : Nat
  /-- Number of WOTS+C chains (`64` for `n = 16, w = 4` without checksum chains). -/
  l : Nat
  /-- WOTS+C target digit sum (`swn`) enforced by counter grinding. -/
  swn : Nat
  /-- Kept subtree height `b <= h` (`13` for Light, `20` for Standard, `26` for Full). -/
  keptSubtreeHeight : Nat
  /-- Lowest cached tree level (`3` for Light level-3-only, `5` for Standard levels 5..20). -/
  cacheMinLevel : Nat
  /-- Whether the cache stores all levels `cacheMinLevel .. keptSubtreeHeight` (`true`) or only `cacheMinLevel` (`false`). -/
  cacheAllUpperLevels : Bool
  /-- Hardware-enforced per-key signature budget cap via Baochip one-way counters. -/
  maxSignatureBudget : Nat
  /-- Tweak / address layout. -/
  tweakLayout : TweakLayout
  /-- Message-digest call layout (`oneCall` vs `upstreamTwoCall`). -/
  digestLayout : DigestLayout
  deriving DecidableEq, Repr

namespace Params

/-- Byte offset of the `n`-byte randomizer `rho` (`leanSphincs-S-keccak.md` section 11). -/
def offRho (_ : Params) : Nat := 0

/-- Byte offset of the `k` FORS openings (`sk` + `a`-node path per tree). -/
def offFors (p : Params) : Nat := p.n

/-- Byte offset of the 4-byte little-endian WOTS+C counter `c`. -/
def offCounter (p : Params) : Nat := p.offFors + p.k * (p.a + 1) * p.n

/-- Byte offset of the `l` WOTS+C chain values `sigma_0 .. sigma_{l-1}`. -/
def offWots (p : Params) : Nat := p.offCounter + 4

/-- Byte offset of the `h`-node XMSS authentication path. -/
def offAuth (p : Params) : Nat := p.offWots + p.l * p.n

/-- Total serialized signature size in bytes (`offAuth + h * n`). -/
def sigBytes (p : Params) : Nat := p.offAuth + p.h * p.n

/-- Alias kept for compatibility with single-layer signature size callers. -/
abbrev singleLayerSigBytes (p : Params) : Nat := p.sigBytes

/-- Number of `Keccak-f[1600]` permutations (`rate = 136` bytes) for one `keccak256` call on `inputBytes`. -/
def keccakPerms (inputBytes : Nat) : Nat :=
  inputBytes / 136 + 1

/-- Number of `keccak256` calls used to derive the message digest (`1` or `2`). -/
def digestCalls (p : Params) : Nat :=
  match p.digestLayout with
  | .oneCall => 1
  | .upstreamTwoCall => 2

/-- Constant WOTS+C chain hash steps performed by the verifier (`l * (w - 1) - swn`). -/
def verifyChainSteps (p : Params) : Nat :=
  p.l * (p.w - 1) - p.swn

/-- Exact constant `keccak256` call count for an admissible signature (`leanSphincs-S-keccak.md` section 1):
    `digestCalls + k * a (unrooted FORS leaf + a-1 nodes) + 1 (WOTS+C encoding) + verifyChainSteps + 1 (WOTS leaf) + h (XMSS path)`. -/
def verifyCalls (p : Params) : Nat :=
  p.digestCalls + p.k * p.a + 1 + p.verifyChainSteps + 1 + p.h

/-- Exact constant `Keccak-f[1600]` permutation count for an admissible signature:
    each call over `L` input bytes costs `L / 136 + 1` permutations (`P || address` prefix is `p.n + 16` bytes). -/
def verifyPerms (p : Params) : Nat :=
  let prefixBytes := p.n + 16
  let digestPerms := p.digestCalls * keccakPerms (prefixBytes + 32 + p.n)
  let forsLeafPerms := p.k * keccakPerms (prefixBytes + p.n)
  let forsNodePerms := p.k * (p.a - 1) * keccakPerms (prefixBytes + 2 * p.n)
  let encPerms := keccakPerms (prefixBytes + 2 * p.k * p.n + 4)
  let wotsChainPerms := p.verifyChainSteps * keccakPerms (prefixBytes + p.n)
  let wotsLeafPerms := keccakPerms (prefixBytes + p.l * p.n)
  let xmssPathPerms := p.h * keccakPerms (prefixBytes + 2 * p.n)
  digestPerms + forsLeafPerms + forsNodePerms + encPerms + wotsChainPerms + wotsLeafPerms + xmssPathPerms

/-- Exact number of cached `n`-byte tree nodes under the section 14 cache plan. -/
def cachedNodeCount (p : Params) : Nat :=
  let levels := p.keptSubtreeHeight - p.cacheMinLevel
  if p.cacheAllUpperLevels then
    (2 ^ (levels + 1)) - 1
  else
    2 ^ levels

/-- Cached RRAM node footprint in bytes (`cachedNodeCount * n`). -/
def cachedSubtreeBytes (p : Params) : Nat :=
  p.cachedNodeCount * p.n

/-- Primary baseline: `leanSphincs-s` Light RRAM tier (`b = 13`, level 3 only: 1,024 nodes = 16 KiB, 4,164 B sig). -/
def leanSphincsS_Light : Params := {
  n := 16
  h := 26
  d := 1
  a := 12
  k := 13
  w := 4
  l := 64
  swn := 128
  keptSubtreeHeight := 13
  cacheMinLevel := 3
  cacheAllUpperLevels := false
  maxSignatureBudget := 20000
  tweakLayout := .lean16
  digestLayout := .oneCall
}

/-- `leanSphincs-s` Standard RRAM tier (`b = 20`, levels 5..20: 65,535 nodes = 1,048,560 B <= 1 MiB in Baochip-1x 4 MiB RRAM). -/
def leanSphincsS_Standard : Params :=
  { leanSphincsS_Light with
    keptSubtreeHeight := 20
    cacheMinLevel := 5
    cacheAllUpperLevels := true
    maxSignatureBudget := 2 ^ 21 }

/-- `leanSphincs-f` fast-signing profile (Light RRAM tier: 16 KiB cache, 4,660 B sig, 279 calls / 290 perms). -/
def leanSphincsF_Light : Params := {
  n := 16
  h := 26
  d := 1
  a := 9
  k := 20
  w := 4
  l := 64
  swn := 122
  keptSubtreeHeight := 13
  cacheMinLevel := 3
  cacheAllUpperLevels := false
  maxSignatureBudget := 20000
  tweakLayout := .lean16
  digestLayout := .oneCall
}

/-- Upstream `leanSphincs` baseline (Light RRAM tier: 16 KiB cache, 5,684 B sig, 342 calls / 354 perms). -/
def leanSphincs_Light : Params := {
  n := 16
  h := 26
  d := 1
  a := 10
  k := 24
  w := 4
  l := 64
  swn := 120
  keptSubtreeHeight := 13
  cacheMinLevel := 3
  cacheAllUpperLevels := false
  maxSignatureBudget := 210000
  tweakLayout := .lean16
  digestLayout := .upstreamTwoCall
}

end Params
end LeanKey
