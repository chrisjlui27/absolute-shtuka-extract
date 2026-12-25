import ShtukaThreadedQ.Theorems.Abc
import ShtukaDefinition.Bridge.Statement

/-!
# The candidate Definition over `ℚ` alone gives abc

A copy of `ShtukaThreaded` in which the hypothesis is the candidate Definition over one number field,
`HasDefinitionAt F`, carried by each copied declaration for its own field `F`, instead of over every
number field. Everything compiles with `HasDefinitionAt ℚ` at the top: the rational abc proof calls
the existence step only over `ℚ`.
-/

namespace ShtukaThreadedQ

open ShtukaDefinition.Bridge ShtukaDefinition.Bridge.AbcStatement

/-- **The Definition over `ℚ` gives abc, in the archive's words.** -/
theorem abcInequality_of_definition_rat
    (definition : ∃ D : ShtukaDefinition.SchmidtDatum ℚ, D.GaussianLayer) :
    AbcInequality :=
  haveI : HasDefinitionAt ℚ := ⟨definition⟩
  abcInequality_of_explicit fun n _ _ _ ha hb hco hc => Theorems.abc_explicit n ha hb hco hc

/-- The same with Sernau's `ε` statement as conclusion. -/
theorem sernauAbc_of_definition_rat
    (definition : ∃ D : ShtukaDefinition.SchmidtDatum ℚ, D.GaussianLayer) :
    SernauAbc :=
  abc_of_abcInequality (abcInequality_of_definition_rat definition)

end ShtukaThreadedQ
