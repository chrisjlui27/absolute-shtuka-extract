import Lake
open Lake DSL

/-- Why explicit spectral-point constructions cannot reach the planar crossing point.
Standalone over Mathlib; does not import the root extract. -/
package crossingpoint where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

@[default_target]
lean_lib CrossingPoint where
  srcDir := "src"
