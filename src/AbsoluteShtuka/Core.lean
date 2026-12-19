import P.Framework.GaussianModels.StepRankIntegrals.ArithmeticGaussianGeometry
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.ArakelovDegree
import P.Framework.PointHyperplaneModels.SpectralRepresentations.InftyOnePoint
import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep
import P.AbcPolynomialMethod.AbcOverRationals.TripleLogb

/-!
# The shared core (after the referee's ShtukaCore draft)

* `ArithmeticProofFramework.ArithmeticGaussianGeometry`  the base object
* `ArithmeticProofFramework.ArakelovDegree`              the degree the product inequality buys
* `ArithmeticProofFramework.ResidueGeometry.frobeniusLimitFp`  the Frobenius-twisted limit on P¹(F_p)
* `Arithmetic.IntegerPrimeVanishingCriterion`            the elementary statement the geometry is used to prove

The seams as propositions. `Seam` is proved in `AbsoluteShtuka.Check` from the pruned tree.
-/

namespace ShtukaCore
open ArithmeticProofFramework

/-- A geometry exists. -/
def Existence : Prop := Nonempty ArithmeticGaussianGeometry

/-- The geometry's whole output for rational abc: a uniform budget for the prime-vanishing criterion. -/
def PrimeSelection : Prop :=
  ∃ F : ℕ → ℕ → ℕ → ℕ → ℕ, Arithmetic.RationalAbc.UniformCriterionBudget Arithmetic.IntegerPrimeVanishingCriterion F

/-- The seam: existence of a geometry gives prime selection. -/
def Seam : Prop := Existence → PrimeSelection

end ShtukaCore
