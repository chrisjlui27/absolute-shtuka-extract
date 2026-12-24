import AbsoluteShtuka.Chain.S01Reduce
import AbsoluteShtuka.Chain.S02Encode
import AbsoluteShtuka.Chain.S03WittDerivative
import AbsoluteShtuka.Chain.S04Criterion
import AbsoluteShtuka.Chain.S05Certificate
import AbsoluteShtuka.Chain.S06Geometry
import AbsoluteShtuka.Chain.S07PrimeSelection
import AbsoluteShtuka.Chain.S08DualNumber
import AbsoluteShtuka.Chain.S09LowerBound
import AbsoluteShtuka.Chain.S10Flat
import AbsoluteShtuka.Chain.S11Existence
import AbsoluteShtuka.Proof
import AbsoluteShtuka.Proof.EveryEpsilon
import AbsoluteShtuka.Bridges

/-!
# The proof as one chain of eleven steps

One module per step of `CONSOLIDATED.md` and of the consolidated account. Read bottom up:

| step | module | statement |
|---|---|---|
| 8 | `S08DualNumber` | cheap crossing and cheap routing are incompatible (ours: compression + parity) |
| 9 | `S09LowerBound` | hence the tensor lower bound LB |
| 10 | `S10Flat` | LB ⇔ a flat exists; LB gives a Liouville flat certificate |
| 11 | `S11Existence` | a flat certificate gives a geometry |
| 6 | `S06Geometry` | the geometry (the shtuka) and its Arakelov degree |
| 7 | `S07PrimeSelection` | a geometry gives the criterion budget (the only use of the geometry) |
| 4 | `S04Criterion` | the criterion budget: the interface |
| 3 | `S03WittDerivative` | Witt interpolation and elimination |
| 2 | `S02Encode` | a small radical becomes high multiplicity |
| 5 | `S05Certificate` | a budget gives radical bounds above cutoffs |
| 1 | `S01Reduce` | radical bounds above tower-bounded cutoffs give abc |

The cutoffs of the geometry's budget are below `tower 2 (12j + 65)` (`Proof.cutoff_le_tower`, human proof §9).
-/

namespace AbsoluteShtuka.Chain
open AbsoluteShtuka.Proof Arithmetic.AbcPolynomialMethod

/-- **Existence of the geometry**, steps 8 → 9 → 10 → 11. -/
theorem existence : Existence :=
  step11_existence_of_flat (step10_flat_of_lowerBound (step9_lowerBound_of step8_dualNumber))

/-- **Effective abc from one geometry**, steps 7 → 5 → 1. -/
theorem abc_of_geometry (A : Shtuka) : AbcInequality :=
  abcStatementNaturalInequalityAt
    (step5_radicalBound_of_budget geometryBudget (step7_interface A)) cutoff_le_tower step1_radicalBounds_give_abc

/-- **Effective abc**, with no hypothesis. -/
theorem abc : AbcInequality := existence.elim abc_of_geometry

/-- **Effective abc for every `ε > 0`**, with no hypothesis: coprime positive `a + b = c` satisfy
`c ≤ tower 3 (12⌈1/ε⌉ + 78) · rad(abc)^(1 + ε)`. An elementary corollary of `abc` (`Proof.EveryEpsilon`). -/
theorem abc_every_eps (ε : ℝ) (hε : 0 < ε) :
    AbcStatement.NaturalInequalityAt ε (AbcStatement.tower 3 (12 * ⌈1 / ε⌉₊ + 78) : ℕ) :=
  abc_every_eps_of_abc abc ε hε

/-- The same statement as the release's `AbcInequalityRationals.Statement`. -/
theorem abc_release : AbcInequalityRationals.Statement := AbsoluteShtuka.abc_release_of_shtuka existence

end AbsoluteShtuka.Chain
