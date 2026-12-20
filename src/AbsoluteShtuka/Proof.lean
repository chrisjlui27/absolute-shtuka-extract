import AbsoluteShtuka.Proof.Statement
import AbsoluteShtuka.Proof.Encoding
import AbsoluteShtuka.Proof.WittDerivative
import AbsoluteShtuka.Proof.Criterion
import AbsoluteShtuka.Proof.Certificate
import AbsoluteShtuka.Proof.Geometry
import AbsoluteShtuka.Proof.Degree
import AbsoluteShtuka.Proof.Lifts
import AbsoluteShtuka.Proof.DigitModels
import AbsoluteShtuka.Proof.PrimeSelection
import AbsoluteShtuka.Proof.Existence
import AbsoluteShtuka.Proof.Constants
import AbsoluteShtuka.Proof.Definition

/-!
# The abc proof, by its concepts

This module is the top of the readable layer. Each import is one section of the readable proof
("The abc proof in Alpöge's Lean, told as mathematics"):

| § | module | exports |
|---|---|---|
| 1 | `Proof.Statement` | `AbcInequality`, `RadicalBoundAbove`, `radicalBounds_give_abc` |
| 2 | `Proof.Encoding` | `primePowerGrouping`, `smallRadicalEncoding` |
| 3 | `Proof.WittDerivative` | `wittInterpolation`, `wittElimination`, `ShiftDerivation` |
| 4 | `Proof.Criterion` | `PrimeVanishingCriterion`, `CriterionBudget`, `criterionBudget_of_coprime` |
| 5 | `Proof.Certificate` | `auxiliaryForm`, `stageSpaceNonzero`, `certificate_mem_nullSpace`, `criterion_gives_radicalBound`, `radicalBound_of_budget` |
| 6 | `Proof.Geometry` | `Geometry` |
| 7 | `Proof.Degree`, `Proof.Lifts`, `Proof.DigitModels`, `Proof.PrimeSelection` | `arakelovDegree_exists`, `liftFamily`, `digitModelPinch`, `goodPrimeSelection_of_geometry`, `criterionBudget_of_geometry` |
| 8 | `Proof.Existence` | `Existence`, `flat_val_lt_crofton` |
| 9 | `Proof.Constants` | `wittDepth`, `radicalCutoff`, `geometryBudget`, `cutoff_le_tower` |
| 10 | `Proof.Definition` | `budget_of_goodPrimeSelection`, `abc_of_budget`, `cutoff_le_of_growth`, `PrimeRanking`, `PrimeRanking.abc` |

The proof of `abc_of_geometry` below reads, in words: *a geometry selects good primes (§7), so the prime-vanishing
criterion holds at the geometry's budget (§4); the certificate argument turns the criterion into a radical bound
above a cutoff (§5, via the encoding of §2 and the Witt elimination of §3); the cutoffs are below
`tower 2 (12j + 65)` (§9); and radical bounds below towers are abc (§1).*
-/

namespace AbsoluteShtuka.Proof
open Arithmetic.AbcPolynomialMethod

/-- §7 + §5: one geometry gives the radical bound for every `j ≥ 2` above the geometry's cutoff. -/
theorem radicalBound_of_geometry (A : Geometry) :
    ∀ j, 2 ≤ j → RadicalBoundAbove j (radicalCutoff geometryBudget j) :=
  radicalBound_of_budget geometryBudget (criterionBudget_of_geometry A)

/-- **Effective abc from one geometry.** -/
theorem abc_of_geometry (A : Geometry) : AbcInequality :=
  abcStatementNaturalInequalityAt (radicalBound_of_geometry A) cutoff_le_tower radicalBounds_give_abc

/-- The logarithmic form, from the same radical bounds. -/
theorem logRadicalBound_of_geometry (A : Geometry) : LogRadicalBound :=
  fun a b c ha hb hab e hc hl => by
    simpa using towerIdealMembership (radicalBound_of_geometry A) cutoff_le_tower logRadicalForm
      a b c ha hb hab e hc (by simpa using hl)

/-- **Effective abc from existence**, the extract's main theorem in readable form. -/
theorem abc (h : Existence) : AbcInequality := h.elim abc_of_geometry

/-- The geometry as a prime ranking (§10): rule `geometryRule`, cutoffs below `tower 2 (12j + 65)`. -/
def primeRanking_of_geometry (A : Geometry) : PrimeRanking :=
  ⟨geometryRule, goodPrimeSelection_of_geometry A, 12, 65, cutoff_le_tower⟩

end AbsoluteShtuka.Proof
