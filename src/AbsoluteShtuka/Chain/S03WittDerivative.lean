import AbsoluteShtuka.Chain.S02Encode
import AbsoluteShtuka.Proof.WittDerivative

/-!
# Step 3. Witt digits and the translation derivative

*Human proof §3.* In Witt coordinates mod `p`, the translation derivative (whose `p`-th power is the shift, via the
carries: `D₀^p = ∂/∂x₁`, release `sIdentity_4`) removes digits at cost below one each. Jets, whose `p`-map is zero,
fail at the lemma's own parameters.

Output: interpolation on a small box and elimination to a binary form, used downstream (the interpolation theorem is consumed on the geometry side, not by step 5).
Note: the determinant elimination `ShiftDerivation.elim_step` is not in the closure of `Chain.abc`; the chain
uses the release's `finsuppIdentity_34` and `pushNotInProof_2`.
-/

namespace AbsoluteShtuka.Chain
open AbsoluteShtuka.Proof

/-- **Step 3a.** Vanishing on a small integer box gives vanishing at every integer Witt point
(release `arithmeticInProof_46`). -/
theorem step3_wittInterpolation : WittInterpolation := wittInterpolation

/-- **Step 3b.** Elimination: a nonzero homogeneous form of degree `≤ κ` in the derivative ideal
(release `WittCoordinateVanishing.elim`). -/
theorem step3_wittElimination : WittElimination := wittElimination

end AbsoluteShtuka.Chain
