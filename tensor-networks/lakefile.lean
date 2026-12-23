import Lake
open Lake DSL

/-- Tensor networks, holography and the planar crossing point: why averaging cut ranks
(Crofton / direction averages of one-dimensional points) cannot give a curved spectral point.
Standalone over Mathlib; does not import the root extract. -/
package tensornetworks where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

@[default_target]
lean_lib TensorNetworks where
  srcDir := "src"
