import AbsoluteShtuka.Bridges
import AbsoluteShtuka.FrobeniusLine
import AbsoluteShtuka.CriterionBasics
import AbsoluteShtuka.PrimeSelectionCounting
import AbsoluteShtuka.BadPrimeEleven
import AbsoluteShtuka.BadPrimeCriterion
import P.AbcPolynomialMethod.MultiPrimeLifting.SubringMembershipScale

/-!
# Cross-links and axiom checks for the Dec 19 modules

* The restated window and the copied per-prime clause are the release's / `CriterionBasics`' own, by `rfl`.
* `#print axioms` for each headline theorem: all report `[propext, Classical.choice, Quot.sound]` at most.
-/

/-- `windowPrimes` (restated so `PrimeSelectionCounting` needs only Mathlib) is the release's window. -/
theorem AbsoluteShtuka.PrimeSelection.windowPrimes_eq_primesInProof_5 (J : ℝ) :
    AbsoluteShtuka.PrimeSelection.windowPrimes J = ExplicitBounds.primesInProof_5 J := rfl

/-- The copy of `GoodAt` in `BadPrimeCriterion` is the one in `CriterionBasics`. -/
theorem AbsoluteShtuka.BadPrimeCriterion.goodAt_eq :
    @AbsoluteShtuka.BadPrimeCriterion.GoodAt = @AbsoluteShtuka.Criterion.GoodAt := rfl

#print axioms AbsoluteShtuka.abc_release_of_shtuka
#print axioms AbsoluteShtuka.logRadical_of_shtuka
#print axioms AbsoluteShtuka.polyNaturalInequality_holds
#print axioms AbsoluteShtuka.FrobeniusLine.isStarExtremal_iff_ae_grid
#print axioms AbsoluteShtuka.FrobeniusLine.grid_gap_eq_iff
#print axioms AbsoluteShtuka.FrobeniusLine.frobeniusLimitFp_eq_onePointData
#print axioms AbsoluteShtuka.Criterion.criterion_zero_stages
#print axioms AbsoluteShtuka.Criterion.criterion_iff_forall_exists_goodAt
#print axioms AbsoluteShtuka.PrimeSelection.exists_prime_good
#print axioms AbsoluteShtuka.BadPrime.prime_eq_eleven_of_common_root
#print axioms AbsoluteShtuka.BadPrimeCriterion.not_goodAt_eleven
#print axioms AbsoluteShtuka.BadPrimeCriterion.criterion_prime_ne_eleven
