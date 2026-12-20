import AbsoluteShtuka.Proof.Statement
import AbsoluteShtuka.Proof.Certificate
import AbsoluteShtuka.Proof.PrimeSelection

/-!
# §10 What The Definition must contain

Readable proof, §10 "What The Definition must contain".

Sections 1–5 and 9 are elementary and proved outright. The only thing the abc argument takes from outside them is a
**criterion budget** `F` (§4) whose cutoffs stay below a tower of height 2. `abc_of_budget` proves exactly that:
*any* object that supplies such an `F` proves effective abc, with constant `tower 3 (x + 1)` whenever the cutoff
`B_{n+2}(F) ≤ tower 2 x`.

So a candidate Definition has three jobs:

1. a **local Witt derivative** at each prime (the shift identity, §3), which the release proves for Witt vectors
   and which does not choose the prime (`AbsoluteShtuka.WittDerivative.shift_does_not_choose_prime`);
2. a **global prime-ranking object** that chooses the prime and so yields `CriterionBudget F`: in the release, a
   `Geometry` via §7 (`AbsoluteShtuka.Proof.criterionBudget_of_geometry`);
3. **existence** of that object (§8), in the release via the tensor lower bound.

Job 2 has a sharper form. In the release the geometry is used at exactly one step,
`goodPrimeSelection_of_geometry` (§7d): it gives a **good-prime rule** `GoodPrimeSelection L` (the release's
`MaxIdentityOrderReductionCondition L`, the `rule` hypothesis of `cardCondition_9`). The other hypotheses of
`cardCondition_9` (Witt interpolation, the digit-model pinch, `cardLeSelfPow`, `letILarge`, `constantHInProof`) are
proved without it. So `PrimeRanking` asks for a rule `L`, its good-prime property, and a tower bound on the resulting
cutoffs; `budget_of_goodPrimeSelection` and `PrimeRanking.abc` do the rest.
-/

namespace AbsoluteShtuka.Proof
open Arithmetic.AbcPolynomialMethod

/-- **Any good-prime rule gives a criterion budget**: the five geometry-free hypotheses of `cardCondition_9`
applied to `L`. -/
theorem budget_of_goodPrimeSelection (L : ℕ → ℕ → ℕ) (hL : GoodPrimeSelection L) :
    CriterionBudget (towerConstantsSize L) :=
  criterionBudget_of_coprime _
    (coprimeBudget_of_ruleBudget wittInterpolation _ (ruleBudget_of_goodPrimes digitModelPinch _ hL))

/-- **Any criterion budget gives abc**, with the constant read off its cutoff. -/
theorem abc_of_budget (F : ℕ → ℕ → ℕ → ℕ → ℕ) (hF : CriterionBudget F) (n x : ℕ)
    (hx : radicalCutoff F (n + 2) ≤ AbcStatement.tower 2 x) :
    AbcStatement.NaturalInequalityAt (1 / (n + 1)) (AbcStatement.tower 3 (x + 1) : ℕ) :=
  radicalBounds_give_abc n _ x hx (radicalBound_of_budget F hF (n + 2) (by omega))

/-- A good-prime rule whose rule function grows at most like `m^K` at level `j` has cutoff
`B_j ≤ 2^(2²⁸ j² (j + 300) (m + 1)² K)`, `m = wittDepth j`. -/
theorem cutoff_le_of_growth (L : ℕ → ℕ → ℕ) (K j : ℕ) (hj : 2 ≤ j) (hK : 1 ≤ K)
    (hgrowth : ∀ m, 2 ^ (wittDepth j + 1) ^ 2 ≤ m → L (wittDepth j + 1) m ≤ m ^ K) :
    radicalCutoff (towerConstantsSize L) j ≤ 2 ^ (2 ^ 28 * j ^ 2 * (j + 300) * (wittDepth j + 1) ^ 2 * K) :=
  cutoff_le degreeBudget_le L K j hj hK hgrowth

/-- **A prime ranking**: a good-prime rule and a tower bound on its cutoffs. -/
structure PrimeRanking where
  /-- the scale function of the rule: a good prime exists at scale `rule n m ≤ J` -/
  rule : ℕ → ℕ → ℕ
  /-- the good-prime property (`MaxIdentityOrderReductionCondition rule`) -/
  selects : GoodPrimeSelection rule
  /-- the cutoffs grow at most like `tower 2 (towerA · j + towerC)` -/
  towerA : ℕ
  towerC : ℕ
  cutoff_le : ∀ j, 2 ≤ j → radicalCutoff (towerConstantsSize rule) j ≤ AbcStatement.tower 2 (towerA * j + towerC)

/-- The criterion budget of a prime ranking. -/
theorem PrimeRanking.budget (R : PrimeRanking) : CriterionBudget (towerConstantsSize R.rule) :=
  budget_of_goodPrimeSelection R.rule R.selects

/-- **A prime ranking gives abc** with exponent `1 + 1/(n+1)` and constant `tower 3 (A(n+2) + C + 1)`. -/
theorem PrimeRanking.abc (R : PrimeRanking) (n : ℕ) :
    AbcStatement.NaturalInequalityAt (1 / (n + 1)) (AbcStatement.tower 3 (R.towerA * (n + 2) + R.towerC + 1) : ℕ) :=
  abc_of_budget _ R.budget n _ (R.cutoff_le (n + 2) (by omega))

end AbsoluteShtuka.Proof
