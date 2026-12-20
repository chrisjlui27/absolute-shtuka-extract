import Lake
open Lake DSL

package bsdSquare where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

/-- Unmodified copies of 2,779 modules from github.com/openai/math @ 25d68c07 (lean/OAI), Apache-2.0. -/
lean_lib OAI where
  globs := #[.submodules `OAI.Algebra, .submodules `OAI.Internal, .submodules `OAI.LinearAlgebra, .one `OAI.NumberTheory.BSD.Assembly, .one `OAI.NumberTheory.BSD.Statement, .submodules `OAI.NumberTheory.EllipticRank, .submodules `OAI.NumberTheory.HeckeWeil, .submodules `OAI.NumberTheory.RankCircuits, .submodules `OAI.NumberTheory.ShaFiniteness, .submodules `OAI.NumberTheory.Transcendence]

/-- The release builds the RADCOM half with Lean 4.32 elaboration behaviour (its lakefile's
`radcomOptions`); without these options `C03/Slope/Narrow.lean` fails. -/
lean_lib RADCOM where
  globs := #[.submodules `OAI.NumberTheory.BSD.RADCOM]
  leanOptions := #[
    ⟨`backward.isDefEq.respectTransparency, false⟩,
    ⟨`backward.inferInstanceAs.wrap.reuseSubInstances, false⟩
  ]

/-- Our own files: the seams, the statement audit and readable names. -/
@[default_target] lean_lib BSDSquare where
  srcDir := "src"
  roots := #[`BSDSquare]
  globs := #[.andSubmodules `BSDSquare]
