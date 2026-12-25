import Lake
open Lake DSL

/-- The carry flat model: positivity of the orbit-average carry matrix C₀. Standalone over Mathlib. -/
package carryflatmodel where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

@[default_target]
lean_lib CarryFlatModel where
  srcDir := "src"
