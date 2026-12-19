import P.AbcPolynomialMethod.TowerConstants.SizeHeight
import P.AbcPolynomialMethod.TowerConstants.DepthSuccLeSucc
import P.AbcPolynomialMethod.ExplicitBoundsAssembly.ExpIdentityLogBound
import P.AbcPolynomialMethod.ExplicitBoundsAssembly.DepthBoundDepth
import P.AbcPolynomialMethod.ExplicitBoundsAssembly.OneLeTwoPowPowAdd
import P.AbcPolynomialMethod.ExplicitBoundsAssembly.LogLogPos

/-!
# §9 Constants and the order of quantifiers

Readable proof, §9 "Constants and order of quantifiers".

For each `j ≥ 2` the proof fixes `r = 600j` grouping classes, Witt depth `m = 2^(4j − ⌊j/11⌋ − 2)`
(`depth j`, so Witt length `n = m + 1`), the counting parameters `D, N` and the degree budget `k = size j`. The
cutoff for the radical bound is `B_j = F(3r + 5, 2, m + 1, k) + 2` where `F` is the criterion budget (§4).
Every fact below is arithmetic about these choices; none mentions a triple, a prime or the geometry.

| readable name | release name | content |
|---|---|---|
| `wittDepth` | `RationalAbc.depth` | `m = 2^(4j − j/11 − 2)` |
| `degreeBudget` | `RationalAbc.size` | `k` |
| `radicalCutoff` | `RationalAbc.logRadicalCutoff` | `B_j` |
| `geometryBudget` | `towerConstantsSize arithmeticInProof_7` | the `F` the geometry gives |
| `scaleChoice` | `maxUnfold` | a scale `t` with `t^(530·maxInProof_5 n) ≤ J` and `5(2 log J + 4)^n ≤ √t` |
| `countingFits` | `expIdentityLogBound` | the Siegel count closes at the chosen `D, N, T` |
| `parametersAdmissible` | `depthBoundDepth` | first stage admissible, `1000 ≤ …`, `3r + 5 ≤ k`, `m + 1 ≤ k` |
| `degreeBudget_le` | `cardInProof` | `k ≤ 2^(48 j (m+1))` |
| `cutoff_le` | `depthSuccLeSucc` | polynomial `L` ⇒ `B_j ≤ 2^(2²⁸ j² (j+300) (m+1)² K)` |
| `cutoff_le_tower` | `sizeHeight cardInProof depthSuccLeSucc` | `B_j ≤ tower 2 (12j + 65)` |
| `logRadicalForm` | `logLogPos` | radical bounds below towers ⇒ the `log log log` form |
-/

namespace AbsoluteShtuka.Proof
open Arithmetic Arithmetic.AbcPolynomialMethod

/-- Witt depth `m = 2^(4j − ⌊j/11⌋ − 2)`; the Witt length is `m + 1`. -/
abbrev wittDepth (j : ℕ) : ℕ := RationalAbc.depth j

/-- The degree budget `k` at level `j`. -/
abbrev degreeBudget (j : ℕ) : ℕ := RationalAbc.size j

/-- The cutoff `B_j = F(3·600j + 5, 2, m + 1, k) + 2` for a criterion budget `F`. -/
abbrev radicalCutoff (F : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ := RationalAbc.logRadicalCutoff F j

/-- The criterion budget that the geometry supplies (§7). -/
abbrev geometryBudget : ℕ → ℕ → ℕ → ℕ → ℕ := towerConstantsSize arithmeticInProof_7

theorem scaleChoice : LogArithmeticCondition := maxUnfold

theorem countingFits : RationalAbc.CardConditionLogCondition_2 :=
  ExplicitBounds.EffectiveInequalities.RationalAbc.expIdentityLogBound

theorem parametersAdmissible : RationalAbc.DepthSizeDepthCondition :=
  ExplicitBounds.EffectiveInequalities.RationalAbc.depthBoundDepth

theorem degreeBudget_le : RationalAbc.SizeDepthCondition :=
  ExplicitBounds.EffectiveInequalities.RationalAbc.cardInProof

theorem cutoff_le : DepthCondition_2 := depthSuccLeSucc

/-- **The cutoffs sit below a tower:** `B_j ≤ tower 2 (12j + 65)` for the geometry's budget. -/
theorem cutoff_le_tower : ∀ j : ℕ, 2 ≤ j → radicalCutoff geometryBudget j ≤ AbcStatement.tower 2 (12 * j + 65) :=
  sizeHeight degreeBudget_le cutoff_le

theorem logRadicalForm : RationalAbc.AbcStatementTowerCondition_3 :=
  ExplicitBounds.EffectiveInequalities.RationalAbc.logLogPos

end AbsoluteShtuka.Proof
