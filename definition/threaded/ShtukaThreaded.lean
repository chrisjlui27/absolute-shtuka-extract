import ShtukaThreaded.Theorems.Abc
import ShtukaDefinition.Bridge.Statement

/-!
# The candidate Definition gives the archive's `AbcInequality`

`abcInequality_of_definition`: if every number field carries a Schmidt datum with a Gaussian layer
(the candidate Definition of `ShtukaDefinition`), then the archive's `AbcInequality` holds, the
statement that our chain (`src/AbsoluteShtuka/Chain`, Lean 4.34.1) proves from
`Nonempty ArithmeticGaussianGeometry`. The proof is Sernau's, with the Definition threaded through
as a hypothesis; `CheckThreaded.lean` verifies that its closure contains neither
`AdelicModel.nonempty` nor `LocalLogVolumeFamily.nonempty`.
-/

namespace ShtukaThreaded

open ShtukaDefinition.Bridge ShtukaDefinition.Bridge.AbcStatement

/-- **The Definition gives abc, in the archive's words.** -/
theorem abcInequality_of_definition
    (definition : ∀ (K : Type) [Field K] [NumberField K],
      ∃ D : ShtukaDefinition.SchmidtDatum K, D.GaussianLayer) :
    AbcInequality :=
  haveI : HasDefinition := ⟨definition⟩
  abcInequality_of_explicit fun n _ _ _ ha hb hco hc => Theorems.abc_explicit n ha hb hco hc

/-- The same with Sernau's `ε` statement as conclusion. -/
theorem sernauAbc_of_definition
    (definition : ∀ (K : Type) [Field K] [NumberField K],
      ∃ D : ShtukaDefinition.SchmidtDatum K, D.GaussianLayer) :
    SernauAbc :=
  abc_of_abcInequality (abcInequality_of_definition definition)

end ShtukaThreaded
