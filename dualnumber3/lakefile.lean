import Lake
open Lake DSL

/-- The {2,∞} determinant-parity endgame of `dualNumber_3` (= reading edition's
`off_lines_criterion`), stated and proved standalone over Mathlib. -/
package dualnumber3 where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

@[default_target]
lean_lib DualNumber3 where
  srcDir := "src"
