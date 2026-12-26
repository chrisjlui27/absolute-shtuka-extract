import New.Model.Adelic.Main

/-!
# Schmidt data with a Gaussian layer of any constant `c > 0`

Copy of `ShtukaDefinition.Basic` for the layer-constant patch of Sernau's tree (`lsernau/abc-lean`
@ `6b1a33c` plus `layer-constant/sernau-layer-constant.patch`). The datum is the same
(`SchmidtDatum`). The Gaussian layer is weakened from Sernau's numeral `exp (-5)` to
`exp (-5) / 2 ^ τ` for an exponent `τ : ℕ` (`GaussianLayerAt τ`), and every constant `c > 0` is of
this form for some `τ` (`exists_layerExp`).

In the patched tree a family at exponent `τ` is a `LocalLogVolumeFamily K τ`, and the adelic model
built from it carries the tail exponent `tailExp = layerExp`: the truncation bound of the model
becomes `2 ^ (17 + τ)` instead of `2 ^ 17`. `nonempty_adelicModelAt` is Sernau's step 4 with the
datum in place of the existence theorem. It does not use `LocalLogVolumeFamily.nonempty`.
-/

open NumberField IsDedekindDomain Discrete ValuedModule Tensor Gaussian
open scoped NNReal

noncomputable section

namespace LayerConstant

variable (K : Type) [Field K] [NumberField K]

/-- **Schmidt data over `K`**, as in `ShtukaDefinition.SchmidtDatum`: all fields of Sernau's
`LocalLogVolumeFamily K` but the Gaussian layer. -/
structure SchmidtDatum where
  /-- The global log volume over `K`. -/
  J : ConvexLogVolume K
  /-- Homogeneity, as in `GaussianLogVolume.homogeneous`. -/
  homogeneous : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ K}, v.mulVec.Surjective →
    ∀ c > (0 : ℝ≥0), ∀ p, J.vol v (c • p) = c * J.vol v p
  /-- Chernoff's upper tail, as in `GaussianLogVolume.pairLogVolume_zero_le`. -/
  pairLogVolume_zero_le : ∀ g a, J.toLogVolume.pairLogVolume (frame g a) 0 ≤ laplace a
  /-- The local log volume at a prime. -/
  Δ (𝔭 : HeightOneSpectrum (𝓞 K)) : ConvexLogVolume (𝓞 (AlgebraicClosure K))
  /-- `Δ 𝔭` sees the order at `𝔭`, as in `LocalLogVolumeFamily.hasOrderGE`. -/
  hasOrderGE : ∀ 𝔭 (e : ℕ), ∀ a ∈ 𝔭.asIdeal ^ e, (Δ 𝔭).HasOrderGE (algebraMap _ _ a) e
  /-- Hadamard's bound with no error, as in `LocalLogVolumeFamily.sum_loss_mem_Icc`. -/
  sum_loss_mem_Icc : ∀ (P : Finset _) {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ (𝓞 K)},
    v.mulVec.Surjective → ∀ p,
    ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm * (J.vol (v.mapAlgebraMap K) p - (Δ 𝔭).vol (v.mapAlgebraMap _) p) ∈
      Set.Icc 0 (∑ j, Real.log (mass (v j)))

namespace SchmidtDatum

variable {K}

/-- **The Gaussian layer with constant `c`.** For a profile of variance `12` the pair log volume
`M r`, which plays `E max (X + 1, r)`, drops by at least `c` from `r = 0` to `r = -5`. Sernau's
field `le_pairLogVolume_sub` is `c = exp (-5)`. -/
def GaussianLayerWith (D : SchmidtDatum K) (c : ℝ) : Prop :=
  ∀ g ξ, siteVariance ξ = 12 →
    letI M := D.J.toLogVolume.pairLogVolume (frame g (ξ, 1))
    c ≤ M 0 - M (-5)

/-- **The Gaussian layer at exponent `τ`**: the constant is `exp (-5) / 2 ^ τ`, written so that it
is the field `le_pairLogVolume_sub` of the patched tree. For `τ = 0` it is
`ShtukaDefinition.SchmidtDatum.GaussianLayer`. -/
def GaussianLayerAt (D : SchmidtDatum K) (τ : ℕ) : Prop :=
  ∀ g ξ, siteVariance ξ = 12 →
    letI M := D.J.toLogVolume.pairLogVolume (frame g (ξ, 1))
    Real.exp (-5) ≤ 2 ^ τ * (M 0 - M (-5))

/-- Every constant `c > 0` is at least `exp (-5) / 2 ^ τ` for some `τ`. -/
theorem exists_layerExp {c : ℝ} (hc : 0 < c) : ∃ τ : ℕ, Real.exp (-5) ≤ 2 ^ τ * c := by
  obtain ⟨τ, hτ⟩ := pow_unbounded_of_one_lt (Real.exp (-5) / c) one_lt_two
  exact ⟨τ, by rw [div_lt_iff₀ hc] at hτ; linarith⟩

/-- A layer with a constant `c > 0` is a layer at some exponent `τ`. -/
theorem GaussianLayerWith.exists_gaussianLayerAt {D : SchmidtDatum K} {c : ℝ} (hc : 0 < c)
    (layer : D.GaussianLayerWith c) : ∃ τ : ℕ, D.GaussianLayerAt τ := by
  obtain ⟨τ, hτ⟩ := exists_layerExp hc
  exact ⟨τ, fun g ξ h => hτ.trans (mul_le_mul_of_nonneg_left (layer g ξ h) (by positivity))⟩

/-- A datum with a Gaussian layer at exponent `τ` is a family of local log volumes (of the patched
tree) at the exponent `τ`. -/
def toLocalLogVolumeFamily (D : SchmidtDatum K) (τ : ℕ) (layer : D.GaussianLayerAt τ) :
    LocalLogVolumeFamily K τ where
  toConvexLogVolume := D.J
  homogeneous := D.homogeneous
  pairLogVolume_zero_le := D.pairLogVolume_zero_le
  le_pairLogVolume_sub g ξ h := by simpa only [Gaussian.layerScale_eq] using layer g ξ h
  Δ := D.Δ
  hasOrderGE := D.hasOrderGE
  sum_loss_mem_Icc := D.sum_loss_mem_Icc

end SchmidtDatum

variable {K} in
/-- **The Definition gives the geometry, at any layer constant.** A datum with a Gaussian layer at
exponent `τ` gives an adelic model whose tail exponent is `τ`: its truncation bound is
`exp (2 ^ (17 + τ) ‖F x‖² + 5 - r)`. This is Sernau's step 4 with the datum in place of the
existence theorem (`AdelicModel.exists_of_localLogVolumeFamily` of the patch). -/
theorem nonempty_adelicModelAt (D : SchmidtDatum K) (τ : ℕ) (layer : D.GaussianLayerAt τ) :
    ∃ A : AdelicModel K, A.tailExp = τ :=
  AdelicModel.exists_of_localLogVolumeFamily (D.toLocalLogVolumeFamily τ layer)

end LayerConstant
