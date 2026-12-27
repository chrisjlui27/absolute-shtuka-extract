import OwnAbc.S05Assembly
import OwnAbc.S05Certificate
import OwnAbc.S04Assembly
import OwnAbc.S03Assembly
import OwnAbc.S05A
import OwnAbc.S05Glue
import AbsoluteShtuka.Chain

/-!
# abc along our chain, with every step marked "ours" or "imported"

This is the top of the level-2 proof: our own organization of the abc proof in Alpöge's release, following the
11-step readable chain. Each step is either **ours** (a proof written here from our own understanding, using
Mathlib and only the release's *definitions*, checked by `OwnAbc.Check` and the closure audit) or **imported**
(a theorem of the release, or of an earlier thread of this project, used as is). The imported list is the precise
to-do list for an independent proof.

| step | content | status | Lean |
|---|---|---|---|
| 1 | radical bounds above tower cutoffs ⇒ abc | ours | `abc_of_radicalBound`, `abc_of_radicalBounds` |
| 2a | grouping prime powers | ours | `primePowerGrouping` |
| 2b | small radical ⇒ encoded point with high multiplicities | ours | `smallRadicalEncoding` |
| 3a | Witt interpolation on a box | ours except E1 | `Step3.wittInterpolation_own`, inside `criterionBudget_of_datum` |
| 3b | Witt derivative elimination (needs Witt, not jets) | ours except E1 and the reduction lemma `varArithmeticHouse` | `Step3.wittElimination_own`, inside `abc_of_datum` |
| 4 | coprime-divisor budget ⇒ integer criterion budget | ours | `Step4.criterionBudget_of_coprime` |
| 5a | Siegel count: an auxiliary form exists (weighted Siegel, Witt tails, charts) | ours | `Step5A.auxiliaryForm_own` |
| 5a+3b | glue: the auxiliary form and the elimination give the vanishing statement | ours | `Glue.sizeValue_own` |
| 5b | certificate `(X₁(X₀+X₁))^(2κ+1)` in the stage-2 null space | ours | `Certificate.certificate` |
| 5c | encoding polynomials have small degree and coefficients | ours | `encodingPolynomialsAdmissible` |
| 5d | contradiction: good prime vs small radical | ours | `contradiction` |
| 5e | assembly at the level-`j` parameters | ours | `radicalBound_of_budget` |
| 5f | the level-`j` parameters are admissible (depth `2^(4j − ⌊j/11⌋ − 2)`) | ours | `Params.parametersAdmissible` |
| 5g | the Siegel count closes at those parameters (harmonic Witt gain) | ours | `Count.countClosesAtLevel` |
| 5h | the geometry's cutoffs sit below `tower 2 (12j + 65)` | ours | `Cutoff.cutoff_le_tower` |
| 6 | the datum: one `ArithmeticGaussianGeometry` | the stated input | `Datum` |
| 7 | datum ⇒ good primes ⇒ coprime budget | imported | inside `criterionBudget_of_datum` |
| 8–11 | existence of the datum | imported | `AbsoluteShtuka.Chain.existence` |
-/

namespace OwnAbc
open AbsoluteShtuka.Proof

/-- **The datum**, the stated input: one `ArithmeticGaussianGeometry` (Alpöge's release object; this project's
"shtuka" of track 36). Definition v4's adelic model is Sernau's corresponding object; the release does not read it. -/
abbrev Datum : Type 1 := Geometry

/-- Step 1, final form (ours): radical bounds at every level `j ≥ 2` above cutoffs `B_j ≤ tower 2 (12j + 65)`
give effective abc with constant `tower 3 (12n + 90)`. -/
theorem abc_of_radicalBounds (B : ℕ → ℕ) (hR : ∀ j, 2 ≤ j → RadicalBoundAbove j (B j))
    (hB : ∀ j, 2 ≤ j → B j ≤ tower 2 (12 * j + 65)) : OwnAbc.AbcInequality := by
  intro n
  have h := abc_of_radicalBound n (B (n + 2)) (12 * n + 89) (by
    have := hB (n + 2) (by omega); rwa [show 12 * (n + 2) + 65 = 12 * n + 89 by ring] at this)
    (hR (n + 2) (by omega))
  rwa [show 12 * n + 89 + 1 = 12 * n + 90 by ring] at h

/-- **From the datum to a criterion budget**: step 7 imported (good primes ⇒ rule budget), step 3a partly ours
(`Step3.wittInterpolation_own`: everything but E1 ours), step 4 ours. -/
theorem criterionBudget_of_datum (A : Datum) : CriterionBudget geometryBudget :=
  Step4.criterionBudget_of_coprime _
    (coprimeBudget_of_ruleBudget Step3.wittInterpolation_own _
      (ruleBudget_of_goodPrimes digitModelPinch _ (goodPrimeSelection_of_geometry A)))

/-- **abc from the datum.** Ours: steps 1, 2, 4, 5a–5h, the 5a+3b glue, 3a and 3b except E1 and the reduction lemma, and this assembly. Imported: the rest (see the table). -/
theorem abc_of_datum (A : Datum) : AbcStatement.AbcInequality :=
  (Bridge.abcInequality_iff).mp <| abc_of_radicalBounds _
    (radicalBound_of_budget Bridge.countingFits Bridge.parametersAdmissible
      (Glue.sizeValue_own Step5A.auxiliaryForm_own Step3.wittElimination_own)
      Bridge.encodingPolynomialsAdmissible
      Certificate.certificate geometryBudget (criterionBudget_of_datum A))
    (fun j hj => by rw [Bridge.tower_eq]; exact Bridge.cutoff_le_tower j hj)

/-- **abc**, with the existence of the datum imported (steps 8–11). -/
theorem abc : AbcStatement.AbcInequality := AbsoluteShtuka.Chain.existence.elim abc_of_datum

end OwnAbc
