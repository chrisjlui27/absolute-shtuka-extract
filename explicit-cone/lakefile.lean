import Lake
open Lake DSL

/-- Explicit pieces of the cone X of limit filtrations, and the no-go for finite (atomic) models.
Standalone over Mathlib; does not import the root extract. -/
package explicitcone where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

@[default_target]
lean_lib ExplicitCone where
  srcDir := "src"
