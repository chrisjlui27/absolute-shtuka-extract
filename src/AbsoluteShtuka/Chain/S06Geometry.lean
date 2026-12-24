import AbsoluteShtuka.Chain.S05Certificate
import AbsoluteShtuka.Proof.Geometry
import AbsoluteShtuka.Proof.Degree

/-!
# Step 6. The geometry (the "shtuka")

*Human proof §6.* The release's `ArithmeticGaussianGeometry` (the name was chosen by Sutherland's readable edition, not by the authors): real-valued rank with Gaussian noise, places with a scale
flow, reduction mod `p`, and a product inequality (`primeDefectBound`). 34 Lean fields; the abc proof reads 33. It
never mentions a triple, the radical, or Frobenius.

The one consequence the abc half reads first: every geometry carries an Arakelov degree, bounded at 2000.
-/

namespace AbsoluteShtuka.Chain
open AbsoluteShtuka.Proof

/-- The object called the absolute shtuka in this project. -/
abbrev Shtuka := Geometry

/-- The hypothesis of the abc half: a geometry exists. Steps 8–11 prove it. -/
abbrev Existence : Prop := Nonempty Shtuka

/-- **Step 6.** Every geometry has an Arakelov degree (release `nonempty_arakelovDegree`). -/
theorem step6_arakelovDegree (A : Shtuka) : Nonempty (ArakelovDegree A) := arakelovDegree_exists A

end AbsoluteShtuka.Chain
