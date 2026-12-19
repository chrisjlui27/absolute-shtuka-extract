import P.Framework.GaussianModels.StepRankIntegrals.ArithmeticGaussianGeometry
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.ArakelovDegree
import P.Framework.PointHyperplaneModels.SpectralRepresentations.InftyOnePoint
import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep
import P.AbcPolynomialMethod.AbcOverRationals.TripleLogb

/-!
# The shared core (after the referee's ShtukaCore draft)

* `ArithmeticProofFramework.ArithmeticGaussianGeometry`  the base object
* `ArithmeticProofFramework.ArakelovDegree`              the degree the product inequality buys
* `ArithmeticProofFramework.ResidueGeometry.frobeniusLimitFp`  the Frobenius-twisted limit on P¹(F_p): a strong
  Harder–Narasimhan limit of the parabolic bundle at the p+1 points of P¹(F_p), already reached at f = 0 for
  integer data (`AbsoluteShtuka.FrobeniusLine.frobeniusLimitFp_eq_onePointData`); `IsStarExtremal` is equality in
  `setoidBound` and means the weight lies on the grid μ·p^ℤ (`isStarExtremal_iff_ae_grid`)
* `Arithmetic.IntegerPrimeVanishingCriterion`            the elementary statement the geometry is used to prove: a
  Liouville inequality at one p-adic place in Witt coordinates. In general it needs a chosen prime
  (`AbsoluteShtuka.BadPrimeCriterion.not_goodAt_eleven`).

The seams as propositions. `Seam` is proved in `AbsoluteShtuka.Check` from the pruned tree.
-/

namespace ShtukaCore
open ArithmeticProofFramework

/-- A geometry exists. -/
def Existence : Prop := Nonempty ArithmeticGaussianGeometry

/-- The geometry's whole output for rational abc: a uniform budget for the prime-vanishing criterion.
The name follows the referee draft. The choosing of primes inside it is elementary counting (Markov, union bound,
pigeonhole over the window `[J¹⁰, 2J¹⁰]`, see `AbsoluteShtuka.PrimeSelectionCounting`); the geometry's own input
is the lifts (`lift_spec`) and the `liouville` field. -/
def PrimeSelection : Prop :=
  ∃ F : ℕ → ℕ → ℕ → ℕ → ℕ, Arithmetic.RationalAbc.UniformCriterionBudget Arithmetic.IntegerPrimeVanishingCriterion F

/-- The seam: existence of a geometry gives prime selection. -/
def Seam : Prop := Existence → PrimeSelection

end ShtukaCore
