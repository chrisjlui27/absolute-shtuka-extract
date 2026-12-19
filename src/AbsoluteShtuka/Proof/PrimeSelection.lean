import AbsoluteShtuka.Proof.Lifts
import AbsoluteShtuka.Proof.DigitModels
import AbsoluteShtuka.Proof.WittDerivative
import AbsoluteShtuka.Proof.Criterion
import AbsoluteShtuka.Proof.Constants
import AbsoluteShtuka.AbcFromShtuka
import P.AbcPolynomialMethod.TowerConstants.Rules
import P.AbcPolynomialMethod.IntegerPointAtomBounds.LetILarge

/-!
# §7d Selecting the prime: from a geometry to a criterion budget

Readable proof, §7 "From geometry to a good prime", the selection step (doc section "Selecting the prime").

The idea: few primes divide a bounded integer. In the window `[J*¹⁰, 2 J*¹⁰]`, `J* = 16k log c`, the product
formula gives a budget; Markov plus a union bound find a prime avoiding every bad set; the Witt length enters only
through the low-digit induction and the scale. The chain in Lean:

1. `goodPrimeSelection_of_geometry A`: degree (§7a) + scale (§9) + root-prime data from lifts (§7b) give the
   order-reduction rule `GoodPrimeSelection geometryRule`: for rule systems in the order-reduction regime, at scale
   `geometryRule n m ≤ J`, a good prime exists (`PrimeNeZeroCondition_39`). This is the **only** step that uses `A`.
2. `ruleBudget_of_goodPrimes`: with the digit-model pinch (§7c), any such rule gives a budget for rule systems.
3. `coprimeBudget_of_ruleBudget`: with Witt interpolation (§3), a rule-system budget gives the coprime-form
   criterion budget.
4. `criterionBudget_of_coprime` (§4): coprime form ⇒ the integer criterion.

`criterionBudget_of_geometry A : CriterionBudget geometryBudget` is the composite, and the release's own composite
`Arithmetic.AbcPolynomialMethod.budget_of_geometry` is the same term.

| readable name | release name |
|---|---|
| `geometryRule` | `Arithmetic.AbcPolynomialMethod.arithmeticInProof_7` |
| `GoodPrimeSelection L` | `MaxIdentityOrderReductionCondition L` |
| `goodPrimeSelection_of_geometry` | `arithmeticCondition_19_of A maxUnfold (arithmeticCondition_10 arithmeticInProof_60)` |
| `RuleSystemBudget F` | `CardCondition_10 F` |
| `ruleBudget_of_goodPrimes` | `cardLeSelfPow` |
| `coprimeBudget_of_ruleBudget` | `ExplicitBounds.AtomDepTheory_2.letILarge` |
| `criterionBudget_of_geometry` | `cardCondition_9 …` = `budget_of_geometry` |
-/

namespace AbsoluteShtuka.Proof
open Arithmetic.AbcPolynomialMethod

/-- The scale function of the geometry's selection rule. -/
abbrev geometryRule : ℕ → ℕ → ℕ := arithmeticInProof_7

/-- **Good-prime selection at scale `L`**: every rule system in the order-reduction regime has a good prime once
`L n m ≤ J`. -/
abbrev GoodPrimeSelection (L : ℕ → ℕ → ℕ) : Prop := MaxIdentityOrderReductionCondition L

/-- **The geometry's step.** -/
theorem goodPrimeSelection_of_geometry (A : Geometry) : GoodPrimeSelection geometryRule :=
  arithmeticCondition_19_of A scaleChoice @rootPrimeData_of_lifts

/-- A budget `F c n E k` for rule systems. -/
abbrev RuleSystemBudget (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := CardCondition_10 F

theorem ruleBudget_of_goodPrimes :
    DigitModelPinch → ∀ L, GoodPrimeSelection L → RuleSystemBudget (constantFamilyComparisonConstant_2 L) :=
  cardLeSelfPow

theorem coprimeBudget_of_ruleBudget :
    WittInterpolation → ∀ F, RuleSystemBudget F → CoprimeCriterionBudget (towerConstantsSize_3 F) :=
  ExplicitBounds.AtomDepTheory_2.letILarge

/-- **From one geometry to a criterion budget**, step by step. -/
theorem criterionBudget_of_geometry (A : Geometry) : CriterionBudget geometryBudget :=
  criterionBudget_of_coprime _
    (coprimeBudget_of_ruleBudget wittInterpolation _
      (ruleBudget_of_goodPrimes digitModelPinch _ (goodPrimeSelection_of_geometry A)))

/-- The release's composite is the same statement. -/
theorem criterionBudget_of_geometry' (A : Geometry) : CriterionBudget geometryBudget := budget_of_geometry A

end AbsoluteShtuka.Proof
