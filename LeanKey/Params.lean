/-
  LeanKey.Params — Parameterized leanSPHINCS family configuration.

  Kept fully parametric so experimental profiles (`leanSphincsS`, `leanSphincs`,
  `leanSphincsF`, `leanSphincsLayered`) can be tested on Baochip-1x silicon now
  and swapped for the final Ethereum specification constants without changing
  kernel logic or structural proofs.
-/

namespace LeanKey

/-- Address / tweak encoding style across SPHINCS- and leanSPHINCS families. -/
inductive TweakLayout where
  /-- `keccak256(P ‖ tweak16 ‖ payload)` truncated to `n` bytes (`leanSphincs` / `-s` / `-f`). -/
  | lean16
  /-- EthLib PR #152 layered 16-byte address `lo ‖ hi ‖ type+step ‖ layer ‖ tree ‖ 0³`. -/
  | ethLibLayered16
  /-- FIPS 205 §4.2 32-byte uncompressed ADRS (`C7` / `C13` / `SLH-DSA-Keccak`). -/
  | fips32
  deriving DecidableEq, Repr

/-- Parameter set for a stateless / RRAM-cached hash-based signature instance. -/
structure Params where
  /-- Hash & secret element width in bytes (`16` for 128-bit security). -/
  n : Nat
  /-- Total hypertree height (`26` for `leanSphincs*`). -/
  h : Nat
  /-- Number of hypertree layers (`1` for single-tree `leanSphincs*`, `3` for layered). -/
  d : Nat
  /-- Height of each FORS tree. -/
  a : Nat
  /-- Number of FORS trees. -/
  k : Nat
  /-- Winternitz base (`w = 4` => base-4 digits in `0..3`). -/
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
  deriving DecidableEq, Repr

namespace Params

/-- Total serialized signature size in bytes for single-layer WOTS+C + unrooted FORS + 4B grind counter:
    `n` (randomizer R) + `k * (a + 1) * n` (FORS secrets + auth paths)
    + `l * n` (WOTS+C chains) + `h * n` (XMSS auth path) + `4` (32-bit WOTS+C counter). -/
def singleLayerSigBytes (p : Params) : Nat :=
  p.n + p.k * (p.a + 1) * p.n + p.l * p.n + p.h * p.n + 4

/-- Exact number of cached `n`-byte tree nodes under the §14 cache plan. -/
def cachedNodeCount (p : Params) : Nat :=
  let levels := p.keptSubtreeHeight - p.cacheMinLevel
  if p.cacheAllUpperLevels then
    (2 ^ (levels + 1)) - 1
  else
    2 ^ levels

/-- Cached RRAM node footprint in bytes (`cachedNodeCount * n`). -/
def cachedSubtreeBytes (p : Params) : Nat :=
  p.cachedNodeCount * p.n

/-- Experimental baseline: `leanSphincs-s` (Light RRAM tier: `b = 13`, level 3 only => 1,024 nodes = 16 KiB, 4,164 B sig). -/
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
}

/-- `leanSphincs-s` Standard RRAM tier: `b = 20`, levels 5..20 => 65,535 nodes (1,048,560 B <= 1 MiB in Baochip-1x 4 MiB RRAM). -/
def leanSphincsS_Standard : Params :=
  { leanSphincsS_Light with
    keptSubtreeHeight := 20
    cacheMinLevel := 5
    cacheAllUpperLevels := true
    maxSignatureBudget := 2 ^ 21 }

/-- `leanSphincs-f` fast-signing profile (Light RRAM tier: 16 KiB cache, 4,660 B sig). -/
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
}

/-- Upstream `leanSphincs` baseline (Light RRAM tier: 16 KiB cache, 5,684 B sig, 210K proved sigs). -/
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
}

end Params
end LeanKey
