import PairingBound

/-!
# The upper bound for the pairing, with slack, and two companions

`X` is an entropy cone, `𝓘(Z) = info X Z`, and `s = ⟪𝓘(Z), 𝓘(Z')⟫`. `PairingBound` has the upper bound
`s + H(W) ≤ H(Z')` when `Z` is uniform and `W` is a uniform function of `Z'` independent of `Z`.
Here `W` need not be a function of `Z'`.

* `inner_info_add_inner_info_le` (monogamy): if `Z`, `W` are uniform and independent, then
  `⟪𝓘(Z), 𝓘(Z')⟫ + ⟪𝓘(W), 𝓘(Z')⟫ ≤ H(Z')` for every local `Z'`.
* `entropy_sub_sqrt_le_inner_info`: `⟪𝓘(Z'), 𝓘(W)⟫ ≥ H(W) - √(H(W) H(W | Z'))` for local `Z'`, `W`.
* `inner_info_add_entropy_le_add_sqrt` (the upper bound with slack): if `Z`, `W` are uniform and
  independent, then `s + H(W) ≤ H(Z') + √(H(W) H(W | Z'))`. This is the one step of the general
  bound `s ≤ I(Z; Z')` that concerns the cone; the rest is the choice of `W` for many independent
  copies, which is information theory.
* `dist_info_le_sqrt_add_sqrt`: `d(𝓘(Z), 𝓘(Z')) ≤ √H(Z' | Z) + √H(Z | Z')`.

The conditional entropy `H(W | Z')` is written `entropy (pair W Z') - entropy Z'`.
-/

open Function Finset Real Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace ModP

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {α β γ : Type} {Z : SampleSpace → α}
  {Z' : SampleSpace → β} {W : SampleSpace → γ}

/-- **Monogamy.** Independent uniform variables `Z`, `W` share what a local variable `Z'` has:
`⟪𝓘(Z), 𝓘(Z')⟫ + ⟪𝓘(W), 𝓘(Z')⟫ ≤ H(Z')`. -/
theorem inner_info_add_inner_info_le (hZ : Uniform Z) (hW : Uniform W) (indep : Independent Z W)
    (hZ' : DependsOnFinite Z') :
    ⟪info X Z, info X Z'⟫ + ⟪info X W, info X Z'⟫ ≤ entropy Z' := by
  have joint : Uniform (pair Z W) := indep.uniform_pair hZ hW
  calc ⟪info X Z, info X Z'⟫ + ⟪info X W, info X Z'⟫
    _ = ⟪info X Z', info X Z⟫ + ⟪info X Z', info X W⟫ := by
        rw [inner_comm (info X Z), inner_comm (info X W)]
    _ ≤ ⟪info X Z', info X Z ∔ info X W⟫ := inner_add_inner_le ..
    _ = ⟪info X Z', info X (pair Z W)⟫ := by rw [info_pair indep]
    _ ≤ ⟪info X Z', info X Z'⟫ := joint.inner_info_le dependsOnVar_info hZ'
    _ = entropy Z' := by rw [inner_self, ModP.norm_info_sq hZ']

/-- A local variable `Z'` sees all of a local `W` up to the conditional entropy:
`H(W) - √(H(W) H(W | Z')) ≤ ⟪𝓘(Z'), 𝓘(W)⟫`. The pair `(W, Z')` sees all of `W`, and its point is
within `√H(W | Z')` of the point of `Z'`. -/
theorem entropy_sub_sqrt_le_inner_info (hZ' : DependsOnFinite Z') (hW : DependsOnFinite W) :
    entropy W - √(entropy W * (entropy (pair W Z') - entropy Z')) ≤ ⟪info X Z', info X W⟫ := by
  have hJ : DependsOnFinite (pair W Z') := hW.prodMk hZ'
  have nW : ‖info X W‖ ^ 2 = entropy W := ModP.norm_info_sq hW
  have nZ' : ‖info X Z'‖ ^ 2 = entropy Z' := ModP.norm_info_sq hZ'
  have nJ : ‖info X (pair W Z')‖ ^ 2 = entropy (pair W Z') := ModP.norm_info_sq hJ
  have H0 : 0 ≤ entropy W := nW ▸ sq_nonneg _
  have sees : ‖info X W‖ ^ 2 ≤ ⟪info X (pair W Z'), info X W⟫ :=
    norm_sq_le_inner_info hJ (factorsThrough_pair_left W Z')
  have near : dist (info X (pair W Z')) (info X Z') ^ 2 ≤ entropy (pair W Z') - entropy Z' := by
    have := dist_info_sq_le (X := X) hJ (factorsThrough_pair_right W Z')
    rwa [nJ, nZ'] at this
  have hd : dist (info X (pair W Z')) (info X Z') ≤ √(entropy (pair W Z') - entropy Z') :=
    Real.le_sqrt_of_sq_le near
  have hn : ‖info X W‖ = √(entropy W) := by
    rw [← nW, Real.sqrt_sq (CatZeroCone.norm_nonneg _)]
  have lip := inner_sub_inner_le (info X W) (info X (pair W Z')) (info X Z')
  have bound : ‖info X W‖ * dist (info X (pair W Z')) (info X Z') ≤
      √(entropy W * (entropy (pair W Z') - entropy Z')) := by
    rw [Real.sqrt_mul H0, hn]
    exact mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _)
  rw [inner_comm (info X Z')]
  rw [inner_comm (info X (pair W Z'))] at sees
  linarith

/-- **The upper bound with slack.** Let `Z` and `W` be uniform and independent, and `Z'` local. Then
`⟪𝓘(Z), 𝓘(Z')⟫ + H(W) ≤ H(Z') + √(H(W) H(W | Z'))`. If `W` is a function of `Z'` the slack is zero
(`inner_info_add_entropy_le`). -/
theorem inner_info_add_entropy_le_add_sqrt (hZ : Uniform Z) (hW : Uniform W)
    (indep : Independent Z W) (hZ' : DependsOnFinite Z') :
    ⟪info X Z, info X Z'⟫ + entropy W ≤
      entropy Z' + √(entropy W * (entropy (pair W Z') - entropy Z')) := by
  have mono := inner_info_add_inner_info_le (X := X) hZ hW indep hZ'
  have sees := entropy_sub_sqrt_le_inner_info (X := X) hZ' hW.dependsOnFinite
  rw [inner_comm (info X W)] at mono
  linarith

/-- The points of two local variables are within `√H(Z' | Z) + √H(Z | Z')`: go through the point
of the pair. -/
theorem dist_info_le_sqrt_add_sqrt (hZ : DependsOnFinite Z) (hZ' : DependsOnFinite Z') :
    dist (info X Z) (info X Z') ≤
      √(entropy (pair Z Z') - entropy Z) + √(entropy (pair Z Z') - entropy Z') := by
  have hJ : DependsOnFinite (pair Z Z') := hZ.prodMk hZ'
  have nZ : ‖info X Z‖ ^ 2 = entropy Z := ModP.norm_info_sq hZ
  have nZ' : ‖info X Z'‖ ^ 2 = entropy Z' := ModP.norm_info_sq hZ'
  have nJ : ‖info X (pair Z Z')‖ ^ 2 = entropy (pair Z Z') := ModP.norm_info_sq hJ
  have left : dist (info X (pair Z Z')) (info X Z) ≤ √(entropy (pair Z Z') - entropy Z) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := dist_info_sq_le (X := X) hJ (factorsThrough_pair_left Z Z')
    rwa [nJ, nZ] at this
  have right : dist (info X (pair Z Z')) (info X Z') ≤ √(entropy (pair Z Z') - entropy Z') := by
    refine Real.le_sqrt_of_sq_le ?_
    have := dist_info_sq_le (X := X) hJ (factorsThrough_pair_right Z Z')
    rwa [nJ, nZ'] at this
  calc dist (info X Z) (info X Z')
    _ ≤ dist (info X Z) (info X (pair Z Z')) + dist (info X (pair Z Z')) (info X Z') :=
        dist_triangle ..
    _ ≤ _ := by rw [dist_comm (info X Z)]; exact add_le_add left right

end ModP
