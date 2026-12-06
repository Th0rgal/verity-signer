import Lake
open Lake DSL

package «leankey» where
  version := v!"0.1.0"

@[default_target]
lean_lib «LeanKey» where
  roots := #[`LeanKey.Params, `LeanKey.BootSelfTest]
  precompileModules := false

@[default_target]
lean_lib «Spec» where
  roots := #[`Spec]
  precompileModules := false

@[default_target]
lean_lib «Tests» where
  roots := #[`Tests.Mutants, `Tests.AxiomAudit]
  precompileModules := false
