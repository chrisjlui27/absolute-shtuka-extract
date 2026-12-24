import ShtukaDefinition.Bridge.Statement
import Theorems.Abc

/-!
# Bridge: Sernau's edition proves the archive's `AbcInequality`

The comparison of the statements is in `Bridge.Statement`. Here Sernau's theorems are plugged in.
The version with the candidate Definition as a hypothesis, `abcInequality_of_definition`, is in the
library `ShtukaThreaded` (it restates the nine modules between the existence theorem and abc, and
so cannot be imported next to `Theorems.Abc`).
-/

namespace ShtukaDefinition.Bridge

open AbcStatement

/-! ### The archive's statement from Sernau's tree -/

/-- Sernau's tree proves his explicit statement. -/
theorem sernauAbcExplicit : SernauAbcExplicit :=
  fun n _ _ _ ha hb hco hc => Theorems.abc_explicit n ha hb hco hc

/-- Sernau's tree proves his `ε` statement. -/
theorem sernauAbc : SernauAbc := fun hε => Theorems.abc hε

/-- **The archive's `AbcInequality`, proved by Sernau's tree** (whose only existence input is
`LocalLogVolumeFamily.nonempty`, the candidate Definition; see `Check.lean`). -/
theorem abcInequality : AbcInequality := abcInequality_of_explicit sernauAbcExplicit

end ShtukaDefinition.Bridge
