import Lake
open Lake DSL

/-- Rotations and shears: algebraic cores of the no-go results for explicit
two-symmetry models (Fano in characteristic ≠ 2, Segre conic, zero-one law).
Standalone over Mathlib; does not import the root extract. -/
package shearrotation where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

@[default_target]
lean_lib ShearRotation where
  srcDir := "src"
