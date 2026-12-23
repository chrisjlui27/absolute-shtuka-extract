import Lake
open Lake DSL

/-- Shear lines and the Fano obstruction for frame models of the Gaussian layer.
Standalone over Mathlib; does not import the root extract. -/
package rotationsshears where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

@[default_target]
lean_lib RotationsShears where
  srcDir := "src"
