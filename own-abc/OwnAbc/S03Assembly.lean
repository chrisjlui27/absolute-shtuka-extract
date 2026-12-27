import OwnAbc.S03Iter
import OwnAbc.S03Xi
import OwnAbc.S03E2
import OwnAbc.S03I17
import OwnAbc.S03Red
import OwnAbc.S03Tau
import OwnAbc.S03BoxW
import OwnAbc.S03E1Wire
import P.AbcPolynomialMethod.DerivativeIdealElimination.Elim

/-!
# Step 3a, assembled: what is ours and what is still imported

The release proves 3a (`PrimeIsAlgClosedCondition arithmeticExplicitInequalities`) as
`Ξ-composition (slicing (G(1) from (E3 from (E1, E2))))`. Here:

* **ours:** the root count at level 0 (`root_count`), G(1) from the elimination output (`g1_of_elim`, which also
  replaces the release's use of the ideal-power step T5), the iteration E3 from E1 and E2 (`e3_of`), the
  slicing G(1) ⇒ G(d) (`slicing`, `S03Slice`), and the composition with `Ξ` (`xi_comp`, `S03Xi`);
* **ours given E1:** E2, the one-digit removal (`e2_of`, `S03E2*`), with input 17 (an irreducible polynomial has a
  nonzero level-0 derivative: `input17`, `S03I17*`, in place of the release's `pushNotInProof_2`) ours too;
* **imported:** E1, the quantitative elimination (`hshiftHcoeff …`), except its generic-projection lemma and the
  transcendence-degree count, which are ours (`Proj.proj_own`, `Proj.trdeg_own`). Still not understood in E1: the
  weight count that makes the integral equation monic (`monicMemI`).
-/

noncomputable section

namespace OwnAbc.Step3
open Arithmetic.WittCoordinateVanishing

/-- E1, imported (the release's chain, as wired in `Elim.lean`). -/
theorem e1_imported : PrimeInfiniteCondition_4 :=
  e1_of (mvPolynomialPolynomial_6 Box.box_division Box.box_division_bound dvd_supported
    (hnormHcomapEq Proj.trdeg_own Proj.proj_own)) tau_own

/-- E2: ours, from E1 (imported) and input 17 (ours). -/
theorem e2_own : PrimeIsAlgClosedCondition_5 := e2_of e1_imported input17

/-- **Step 3a**, with everything but E1 ours. -/
theorem wittInterpolation_own : PrimeIsAlgClosedCondition arithmeticExplicitInequalities :=
  xi_comp (slicing (g1_of_elim (e3_of e1_imported e2_own)))

/-- **Step 3b**, with E3, the ideal-power descent and its reduction lemma (`Proj.reduction_own`), the graded part, the
homogeneous extraction and the descent from the algebraic closure ours, and E2 ours given E1; only E1 imported. Wiring
as in `Elim.lean`'s `detRem`. -/
theorem wittElimination_own : MvPolynomialCertIsHomogeneousData :=
  closure_descent (graded (e3_of e1_imported e2_own)
    (descent Proj.reduction_own) extract)

end OwnAbc.Step3
