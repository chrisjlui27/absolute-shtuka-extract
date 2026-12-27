import OwnAbc.S03Iter
import OwnAbc.S03Xi
import OwnAbc.S03Graded
import P.AbcPolynomialMethod.DerivativeIdealElimination.Elim

/-!
# Step 3a, assembled: what is ours and what is still imported

The release proves 3a (`PrimeIsAlgClosedCondition arithmeticExplicitInequalities`) as
`Ξ-composition (slicing (G(1) from (E3 from (E1, E2))))`. Here:

* **ours:** the root count at level 0 (`root_count`), G(1) from the elimination output (`g1_of_elim`, which also
  replaces the release's use of the ideal-power step T5), the iteration E3 from E1 and E2 (`e3_of`), the
  slicing G(1) ⇒ G(d) (`slicing`, `S03Slice`), and the composition with `Ξ` (`xi_comp`, `S03Xi`);
* **imported:** E1, the quantitative elimination (`hshiftHcoeff …`, not yet understood: the generic projection in
  its Noether-normalisation half); and E2, the one-digit removal (`dvdTwo …`, understood on paper, `step3-math.md` §3).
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

/-- **Step 3a**, with everything but E1 and E2 ours. -/
theorem wittInterpolation_own : PrimeIsAlgClosedCondition arithmeticExplicitInequalities :=
  xi_comp (slicing (g1_of_elim (e3_of e1_imported e2_imported)))

/-- **Step 3b**, with E3, the graded part and the homogeneous extraction ours; the ideal-power descent (and the
reduction lemma it uses), and the descent from the algebraic closure, imported. Wiring as in `Elim.lean`'s `detRem`. -/
theorem wittElimination_own : MvPolynomialCertIsHomogeneousData :=
  algebraicClosureCharP (graded (e3_of e1_imported e2_imported)
    (primeOut (varArithmeticHouse cardinalMkLeTrdegMvPolynomial finiteDimensionalIffFg)) extract)

end OwnAbc.Step3
