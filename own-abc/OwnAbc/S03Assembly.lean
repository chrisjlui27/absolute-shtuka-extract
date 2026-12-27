import OwnAbc.S03Iter
import P.AbcPolynomialMethod.DerivativeIdealElimination.Elim

/-!
# Step 3a, assembled: what is ours and what is still imported

The release proves 3a (`PrimeIsAlgClosedCondition arithmeticExplicitInequalities`) as
`Ξ-composition (slicing (G(1) from (E3 from (E1, E2))))`. Here:

* **ours:** the root count at level 0 (`root_count`), G(1) from the elimination output (`g1_of_elim`, which also
  replaces the release's use of the ideal-power step T5), and the iteration E3 from E1 and E2 (`e3_of`);
* **imported:** E1, the quantitative elimination (`hshiftHcoeff …`, not yet understood: the norm on a free box
  quotient); E2, the one-digit removal (`dvdTwo …`, understood on paper, `step3-math.md` §3); the slicing
  G(1) ⇒ G(d) (`wittVectorSupport`, our own argument in `step3-math.md` §2.2); and the composition with `Ξ`
  (`hGGHspan`, `step3-math.md` §2.1).
-/

noncomputable section

namespace OwnAbc.Step3
open Arithmetic.WittCoordinateVanishing

/-- E1, imported (the release's chain, as wired in `Elim.lean`). -/
theorem e1_imported : PrimeInfiniteCondition_4 :=
  hshiftHcoeff (mvPolynomialPolynomial_6 mvPolynomialMvPolynomial asSumSumMembership leftNeZeroOfMulRightNeZeroOfMul_2
    (hnormHcomapEq cardinalMkLeTrdegMvPolynomial finiteDimensionalIffFg)) coeffCMapDomainZero

/-- E2, imported. -/
theorem e2_imported : PrimeIsAlgClosedCondition_5 :=
  dvdTwo supportedSubalgebra leftNeZeroOfMulRightNeZeroOfMul_2 idealSubsetSpan weightBoundFinsuppIdentity e1_imported
    baseExistsEqAddOfLe (outPrime_5 weightBoundFinsuppIdentity) pushNotInProof_2

/-- **Step 3a**, with G(1), E3 and the root count ours. -/
theorem wittInterpolation_own : PrimeIsAlgClosedCondition arithmeticExplicitInequalities :=
  hGGHspan (wittVectorSupport addMonoidAlgebraCoeffLinearEquiv (g1_of_elim (e3_of e1_imported e2_imported)))

end OwnAbc.Step3
