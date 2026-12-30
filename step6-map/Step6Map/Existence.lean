import Step6Map.SchmidtLaw
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.NonemptyArakelovDegree

/-!
# Every ArithmeticGaussianGeometry carries gln's height package

Step 6.A (the release's `nonempty_arakelovDegree`, imported: Zorn + the invariant-solution lemma, with the
product inequality in its "no cycle gains" step) composed with `Step6Map.ofArakelovDegree`.
-/

namespace Step6Map

open ArithmeticProofFramework

theorem nonempty_heightPackage (A : ArithmeticGaussianGeometry) : Nonempty (HeightPackage A) :=
  (nonempty_arakelovDegree A).map ofArakelovDegree

end Step6Map
