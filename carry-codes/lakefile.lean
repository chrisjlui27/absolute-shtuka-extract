import Lake
open Lake DSL

/-- The single carry at three sites reduced to two codes: if the Schur product of two lifted
binary codes is a free (2-saturated) module mod 4, the third code can be re-lifted so that the
three-site dependency lifts mod 4. Standalone over Mathlib. -/
package carrycodes where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

@[default_target]
lean_lib CarryCodes where
  srcDir := "src"
