import Lake
open Lake DSL

/-- Fritz derivations at the residue endpoints of the 2-site integral spectrum, and the Pell no-go.
Standalone over Mathlib; does not import the root extract. -/
package fritzderivation where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

@[default_target]
lean_lib FritzDerivation where
  srcDir := "src"
