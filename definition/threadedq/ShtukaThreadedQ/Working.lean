import ShtukaThreadedQ
import WorkingDefinition.Basic

/-!
# The working Definition over `ℚ` alone gives abc

`ShtukaThreadedQ` threads the Definition through Sernau's rational abc proof one field at a time
(`HasDefinitionAt F`); it compiles with `HasDefinitionAt ℚ` at the top, so the proof never asks for
the Definition over a larger number field. Here the hypothesis is one working Definition over `ℚ`
with the three named hypotheses of `WorkingDefinition.Basic`.
-/

namespace ShtukaThreadedQ

open ShtukaDefinition.Bridge ShtukaDefinition.Bridge.AbcStatement

/-- **The working Definition over `ℚ` gives abc**, in the archive's words. -/
theorem abcInequality_of_workingDefinition_rat (W : WorkingDefinition ℚ)
    (hom : W.Homogeneous) (tail : W.ChernoffTail) (scale : W.LayerScale) : AbcInequality :=
  abcInequality_of_definition_rat ⟨W.toSchmidtDatum hom tail, W.gaussianLayer hom tail scale⟩

/-- The same, with Sernau's `ε` statement. -/
theorem sernauAbc_of_workingDefinition_rat (W : WorkingDefinition ℚ)
    (hom : W.Homogeneous) (tail : W.ChernoffTail) (scale : W.LayerScale) : SernauAbc :=
  sernauAbc_of_definition_rat ⟨W.toSchmidtDatum hom tail, W.gaussianLayer hom tail scale⟩

end ShtukaThreadedQ
