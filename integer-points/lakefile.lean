import Lake
open Lake DSL

/-- Integer ({2,∞}) linear algebra and placed spectral points: scalar characters of
ℤ-spectral points and the Hölder obstruction for per-cut functionals.
Standalone over Mathlib; does not import the root extract. -/
package integerpoints where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

@[default_target]
lean_lib IntegerPoints where
  srcDir := "src"
