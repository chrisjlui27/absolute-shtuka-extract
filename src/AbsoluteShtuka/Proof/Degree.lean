import AbsoluteShtuka.Proof.Geometry
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.NonemptyArakelovDegree
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.DegLog3

/-!
# §7a Arakelov degree and the constant 2000

Readable proof, §7 "From geometry to a good prime", first step (doc section on the Arakelov degree).

Every geometry carries an Arakelov degree `d`: a normalised, additive degree on its submodules that the product
inequality bounds from above. In the classical model `ℤⁿ` it is semistable of slope 0. The abc proof names one
`d` (`arakelovDegree_exists`) and uses only the bound `d.NumberFieldAlgebraMapCondition 2000`
(`degree_bound`), where `2000` is a cap over `16 · 90 + 416`.

| readable name | release name |
|---|---|
| `ArakelovDegree A` | `ArithmeticProofFramework.ArakelovDegree A` |
| `arakelovDegree_exists` | `ArithmeticProofFramework.nonempty_arakelovDegree` |
| `degree_bound` | `ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.degLog_2` |
-/

namespace AbsoluteShtuka.Proof

/-- An Arakelov degree on the geometry `A`. -/
abbrev ArakelovDegree (A : Geometry) := ArithmeticProofFramework.ArakelovDegree A

/-- **Every geometry has a degree.** -/
theorem arakelovDegree_exists (A : Geometry) : Nonempty (ArakelovDegree A) :=
  ArithmeticProofFramework.nonempty_arakelovDegree A

/-- **The degree bound at 2000**, the only property of `d` the abc proof reads. -/
theorem degree_bound {A : Geometry} (d : ArithmeticProofFramework.ArakelovDegree A) :
    d.NumberFieldAlgebraMapCondition 2000 :=
  ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.degLog_2 d

end AbsoluteShtuka.Proof
