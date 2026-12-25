import Lake
open Lake DSL

/-- Machine check of the group-ring case of the ℓ-adic Bini lemma (SD) at ℓ = 2:
if `2^k·⟨N⟩ ≤ ℤ₂[C₂]^{⊗n} ⊗ ⟨2^k⟩` then `N ≤ 3·2^k·#{a : |a| ≤ (n+k)/3}`. -/
package binigroupring where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

@[default_target]
lean_lib BiniGroupRing where
  srcDir := "src"
