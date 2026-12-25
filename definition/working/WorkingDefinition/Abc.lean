import WorkingDefinition.Basic
import ShtukaThreaded

/-!
# The working Definition gives abc

Sernau's abc proof with the Definition threaded in (`ShtukaThreaded`), fed by the map of
`WorkingDefinition.Basic`: the working Definition with the three named hypotheses over every number
field gives the archive's `AbcInequality` and Sernau's `ε` statement. The version that needs the
Definition over `ℚ` only is `ShtukaThreadedQ.Working`.
-/

noncomputable section

namespace WorkingDefinition

open ShtukaDefinition.Bridge ShtukaDefinition.Bridge.AbcStatement in
/-- **The working Definition gives abc**, in the archive's words (the statement our chain proves
from `Nonempty ArithmeticGaussianGeometry`). Sernau's proof, with the Definition threaded in. -/
theorem abcInequality_of_workingDefinition (h : Holds) : AbcInequality :=
  ShtukaThreaded.abcInequality_of_definition (exists_gaussianLayer_of_holds h)

open ShtukaDefinition.Bridge ShtukaDefinition.Bridge.AbcStatement in
/-- The same, with Sernau's `ε` statement as conclusion. -/
theorem sernauAbc_of_workingDefinition (h : Holds) : SernauAbc :=
  ShtukaThreaded.sernauAbc_of_definition (exists_gaussianLayer_of_holds h)


end WorkingDefinition
