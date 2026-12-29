import OwnAbc.S03Iter
import OwnAbc.S03Xi
import OwnAbc.S03E2
import OwnAbc.S03I17
import OwnAbc.S03Red
import OwnAbc.S03Tau
import OwnAbc.S03E1b
import OwnAbc.S03E1a
import OwnAbc.S03E1Wire
import P.AbcPolynomialMethod.DerivativeIdealElimination.Elim

/-!
# Steps 3a and 3b, assembled: all ours

The release proves 3a (`PrimeIsAlgClosedCondition arithmeticExplicitInequalities`) as
`Ξ-composition (slicing (G(1) from (E3 from (E1, E2))))`. Here:

* **ours:** the root count at level 0 (`root_count`), G(1) from the elimination output (`g1_of_elim`, which also
  replaces the release's use of the ideal-power step T5), the iteration E3 from E1 and E2 (`e3_of`), the
  slicing G(1) ⇒ G(d) (`slicing`, `S03Slice`), and the composition with `Ξ` (`xi_comp`, `S03Xi`);
* **ours:** E2, the one-digit removal (`e2_of`, `S03E2*`), with input 17 (an irreducible polynomial has a
  nonzero level-0 derivative: `input17`, `S03I17*`, in place of the release's `pushNotInProof_2`);
* **ours:** E1, the quantitative elimination: the Taylor map (`S03Tau`), box division and its weighted form
  (`S03Box`, `S03BoxW`), the norm E1b (`S03E1b`), the monic equation E1a (`S03E1a*`: generic projection, base change,
  weight count, clearing denominators) and the wiring with the simplex lattice count (`S03E1Wire`).
-/

noncomputable section

namespace OwnAbc.Step3
open Arithmetic.WittCoordinateVanishing

/-- E1, ours (the release's chain shape, as wired in `Elim.lean`, every piece our own proof). -/
theorem e1_own : PrimeInfiniteCondition_4 :=
  e1_of (Box.e1b Box.box_division Box.box_division_bound dvd_supported
    (E1a.e1a_own Proj.trdeg_own Proj.proj_own)) tau_own

/-- E2: ours, from E1 and input 17 (both ours). -/
theorem e2_own : PrimeIsAlgClosedCondition_5 := e2_of e1_own input17

/-- **Step 3a**, ours. -/
theorem wittInterpolation_own : PrimeIsAlgClosedCondition arithmeticExplicitInequalities :=
  xi_comp (slicing (g1_of_elim (e3_of e1_own e2_own)))

/-- **Step 3b**, with E3, the ideal-power descent and its reduction lemma (`Proj.reduction_own`), the graded part, the
homogeneous extraction, the descent from the algebraic closure, E1 and E2 ours. Wiring
as in `Elim.lean`'s `detRem`. -/
theorem wittElimination_own : MvPolynomialCertIsHomogeneousData :=
  closure_descent (graded (e3_of e1_own e2_own)
    (descent Proj.reduction_own) extract)

end OwnAbc.Step3
