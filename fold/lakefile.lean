import Lake
open Lake DSL

/-- Comparison of OpenAI's synthetic square (bsd/) with Alpöge's ArithmeticGaussianGeometry (root
package): the one-factor shadow test. Both dependencies pin Mathlib d13f23b. -/
package fold where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"
require absoluteShtuka from ".."
require bsdSquare from "../bsd"

@[default_target] lean_lib Fold where
  srcDir := "src"
  roots := #[`Fold]
  globs := #[.andSubmodules `Fold]
