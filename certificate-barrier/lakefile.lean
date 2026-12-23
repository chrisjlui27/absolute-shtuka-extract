import Lake
open Lake DSL

/-- Single-network certificate barrier for spectral points whose GHZ prices are cut-decomposable (Crofton).
Standalone over Mathlib; does not import the root extract. -/
package certificatebarrier where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

@[default_target]
lean_lib CertificateBarrier where
  srcDir := "src"
