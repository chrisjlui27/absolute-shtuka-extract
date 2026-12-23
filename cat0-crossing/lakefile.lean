import Lake
open Lake DSL

/-- CAT(0)/strict convexity forbids flat-sided crossing wire metrics. Standalone over Mathlib. -/
package cat0crossing where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

@[default_target]
lean_lib Cat0Crossing where
  srcDir := "src"
