import Lake
open Lake DSL

package «leankey» where
  version := v!"0.1.0"

@[default_target]
lean_lib «LeanKey» where
  roots := #[`LeanKey.Keccak, `LeanKey.Params, `LeanKey.Framing, `LeanKey.Wots, `LeanKey.Fors, `LeanKey.Scheme,
    `LeanKey.Protocol, `LeanKey.SelfTest, `LeanKey.Fast.Lanes, `LeanKey.Fast.Idx, `LeanKey.Fast.Permute,
    `LeanKey.Fast.Sponge, `LeanKey.Fast.Chain, `LeanKey.Fast.Work, `LeanKey.Fast.Wots,
    `LeanKey.Fast.Fors, `LeanKey.Fast.Signer, `LeanKey.Fast.Demo, `LeanKey.Fast.Journal, `LeanKey.Fast.Device,
    `LeanKey.Fast.WordLanes, `LeanKey.Fast.Provision, `LeanKey.Fast.Verify, `LeanKey.Fast.VerifyDigest,
    `LeanKey.Fast.VerifyFors, `LeanKey.Fast.VerifyWots, `LeanKey.Fast.VerifyPath, `LeanKey.Fast.VerifyLayers,
    `LeanKey.Fast.VerifyFull, `LeanKey.Fast.VerifySeal, `LeanKey.Fast.CheckedProvision]
  precompileModules := false

@[default_target]
lean_lib «Spec» where
  roots := #[`Spec, `Spec.Bytes, `Spec.Framing, `Spec.Protocol, `Spec.Signer, `Spec.Lifecycle, `Spec.Correct.Lists, `Spec.Correct.Wots,
    `Spec.Correct.Merkle, `Spec.Correct.Fors, `Spec.Correct.Layers, `Spec.Correct, `Spec.Wallet, `Spec.Emission, `Spec.Fast.Linear, `Spec.Fast.Loops, `Spec.Fast.Permute, `Spec.Fast.Frame, `Spec.Fast.Blocks, `Spec.Fast.Absorb, `Spec.Fast.Sponge, `Spec.Fast.Chain, `Spec.Fast.Work, `Spec.Fast.Demo,
    `Spec.Fast.Address, `Spec.Fast.Secrets, `Spec.Fast.Index, `Spec.Fast.Inputs,
    `Spec.Fast.Counter, `Spec.Fast.Search, `Spec.Fast.Digits, `Spec.Fast.Wots,
    `Spec.Fast.Path, `Spec.Fast.Tree, `Spec.Fast.Root, `Spec.Fast.Fors, `Spec.Fast.Opening,
    `Spec.Fast.Layers, `Spec.Fast.Sign, `Spec.Fast.Provision, `Spec.Fast.Reply, `Spec.Fast.Journal,
    `Spec.Fast.Device, `Spec.Fast.Dispatch, `Spec.Fast.WordLanes, `Spec.Fast.Verify, `Spec.Fast.FixedRelease,
    `Spec.Fast.CheckedCleanup,
    `Spec.Fast.VerifyDigest, `Spec.Fast.VerifyForsIndex, `Spec.Fast.VerifyFors,
    `Spec.Fast.VerifyDigits, `Spec.Fast.VerifyWots, `Spec.Fast.VerifyPath, `Spec.Fast.VerifyLayers]
  precompileModules := false

@[default_target]
lean_lib «Tests» where
  roots := #[`Tests.Keccak, `Tests.Framing, `Tests.Protocol, `Tests.Demo, `Tests.SchemeVectors, `Tests.Scheme, `Tests.Mutants,
    `Tests.MutantsWallet, `Tests.MutantsEmission, `Tests.MutantsReply, `Tests.Reply, `Tests.SelfTest, `Tests.Journal, `Tests.AxiomAudit]
  precompileModules := false

/-- The native run of every check of `Tests.Scheme`, with `--out-dir DIR` for the cross-check. -/
lean_exe «scheme-kat» where
  root := `Tests.Scheme

lean_exe «provision-cost» where
  root := `Tests.ProvisionCost

lean_exe «replay-sw2» where
  root := `Tests.ReplaySW2

lean_exe «reply-kat» where
  root := `Tests.Reply
