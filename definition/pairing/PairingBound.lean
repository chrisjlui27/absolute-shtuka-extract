import New.ModP.Family.Entropy

/-!
# The pairing of two information points and mutual information

`X` is an entropy cone of Luke Sernau's refactor (`ModP.EntropyCone`), and `𝓘(Z) = info X Z` is the
point of a local variable `Z`, with `‖𝓘(Z)‖² = H(Z)`. This file bounds `s = ⟪𝓘(Z), 𝓘(Z')⟫` for two
local variables. Write `H`, `H'`, `J` for the entropies of `Z`, `Z'` and the pair, and
`I = H + H' - J` for the mutual information.

* `entropy_mul_sub_sqrt_le` (the lower bound): `H H' - √(H (J - H) H' (J - H')) ≤ J s`.
* `inner_info_add_entropy_le` (the upper bound, exact case): if `Z` is uniform and `W` is a uniform
  function of `Z'` independent of `Z`, then `s + H(W) ≤ H'`.
* `inner_info_eq_iff_splits` (the flat triangle): for uniform independent `Z`, `W` and a uniform
  `Z'` between `W` and `(Z, W)`, `s = H' - H(W)` iff the pair `𝓘(Z), 𝓘(W)` splits `𝓘(Z')`.
* `exists_remainder`: if `κ E` and `κ' E` together determine a uniform `E`, then
  `𝓘(κ E) ∔ 𝓘(κ' E) = r ∔ 𝓘(E)` for a family `r` of mass `I`, and `2 s = ‖r‖² + I`. So `s = I` iff
  `‖r‖²` equals the mass of `r`. The family `r` is unique (`remainder_unique`).

Nothing here decides whether `s = I`.
-/

open Function Finset Real Discrete CatZeroCone
open Fintype (card)
open scoped NNReal RealInnerProductSpace

namespace PairingBound

/-! ### A quadratic form that is nonnegative on the quadrant -/

/-- If `a² A + 2 a b c + b² B ≥ 0` for all `a, b ≥ 0`, where `A, B ≥ 0`, then `c ≥ -√(A B)`. -/
theorem neg_sqrt_mul_le_of_forall {A B c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ a ^ 2 * A + 2 * a * b * c + b ^ 2 * B) :
    -√(A * B) ≤ c := by
  by_contra hc
  have hc : c < -√(A * B) := not_le.1 hc
  have hc0 : c < 0 := by linarith [Real.sqrt_nonneg (A * B)]
  have hc2 : 0 < c ^ 2 := by nlinarith
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have := h (B + 1) (-c) (by linarith) (by linarith)
    have e : (B + 1) ^ 2 * A + 2 * (B + 1) * -c * c + (-c) ^ 2 * B = -(c ^ 2 * B) - 2 * c ^ 2 := by
      rw [← hA0]; ring
    linarith [mul_nonneg hc2.le hB]
  rcases eq_or_lt_of_le hB with hB0 | hBpos
  · have := h (-c) (A + 1) (by linarith) (by linarith)
    have e : (-c) ^ 2 * A + 2 * -c * (A + 1) * c + (A + 1) ^ 2 * B = -(c ^ 2 * A) - 2 * c ^ 2 := by
      rw [← hB0]; ring
    linarith [mul_nonneg hc2.le hA]
  · have hu : √A ^ 2 = A := Real.sq_sqrt hA
    have hv : √B ^ 2 = B := Real.sq_sqrt hB
    have huv : 0 < √A * √B := mul_pos (Real.sqrt_pos.2 hApos) (Real.sqrt_pos.2 hBpos)
    have := h √B √A (Real.sqrt_nonneg B) (Real.sqrt_nonneg A)
    have e : √B ^ 2 * A + 2 * √B * √A * c + √A ^ 2 * B = 2 * (√A * √B) * (√A * √B + c) := by
      linear_combination (B - 2 * √B ^ 2) * hu - A * hv
    rw [e] at this
    have pos : 0 ≤ √A * √B + c := by
      by_contra neg
      have neg : √A * √B + c < 0 := not_le.1 neg
      nlinarith
    rw [Real.sqrt_mul hA] at hc
    linarith

variable {X : Type*} [CatZeroCone X]

/-- **The angle to a third point.** If `j` sees all of `x` and of `z` (`‖x‖² ≤ ⟪j, x⟫` and
`‖z‖² ≤ ⟪j, z⟫`), then for `a, b ≥ 0`
`(a ‖x‖² + b ‖z‖²)² ≤ ‖j‖² (a² ‖x‖² + b² ‖z‖² + 2 a b ⟪x, z⟫)`: pair `j` with `a x ∔ b z`, by
superadditivity from below and by the Cauchy–Schwarz inequality from above. -/
theorem inner_combination_sq_le (j x z : X) (hx : ‖x‖ ^ 2 ≤ ⟪j, x⟫) (hz : ‖z‖ ^ 2 ≤ ⟪j, z⟫)
    (a b : ℝ≥0) :
    (a * ‖x‖ ^ 2 + b * ‖z‖ ^ 2) ^ 2 ≤
      ‖j‖ ^ 2 * (a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖z‖ ^ 2 + 2 * a * b * ⟪x, z⟫) := by
  have low : a * ‖x‖ ^ 2 + b * ‖z‖ ^ 2 ≤ ⟪j, a • x ∔ b • z⟫ := by
    have super := inner_add_inner_le j (a • x) (b • z)
    rw [CatZeroCone.inner_smul_right, CatZeroCone.inner_smul_right] at super
    nlinarith [mul_le_mul_of_nonneg_left hx a.coe_nonneg,
      mul_le_mul_of_nonneg_left hz b.coe_nonneg]
  have up : ⟪j, a • x ∔ b • z⟫ ≤ ‖j‖ * ‖a • x ∔ b • z‖ := inner_le_norm_mul_norm _ _
  have norm : ‖a • x ∔ b • z‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖z‖ ^ 2 + 2 * a * b * ⟪x, z⟫ := by
    rw [norm_coneAdd_sq, CatZeroCone.norm_smul, CatZeroCone.norm_smul,
      CatZeroCone.inner_smul_smul]
    ring
  have nonneg : (0 : ℝ) ≤ a * ‖x‖ ^ 2 + b * ‖z‖ ^ 2 := by positivity
  calc (a * ‖x‖ ^ 2 + b * ‖z‖ ^ 2) ^ 2 ≤ (‖j‖ * ‖a • x ∔ b • z‖) ^ 2 :=
        pow_le_pow_left₀ nonneg (low.trans up) 2
    _ = _ := by rw [mul_pow, norm]

end PairingBound

namespace ModP

open PairingBound CenteredFamily

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {α β γ : Type} {Z : SampleSpace → α}
  {Z' : SampleSpace → β} {W : SampleSpace → γ}

/-! ### The lower bound -/

/-- **The lower bound.** For local variables `Z`, `Z'` with entropies `H`, `H'` and joint entropy
`J`: `H H' - √(H (J - H) H' (J - H')) ≤ J ⟪𝓘(Z), 𝓘(Z')⟫`. The angle between `𝓘(Z)` and `𝓘(Z')` is
at most the sum of their angles to `𝓘(Z, Z')`. -/
theorem entropy_mul_sub_sqrt_le (hZ : DependsOnFinite Z) (hZ' : DependsOnFinite Z') :
    entropy Z * entropy Z' -
        √(entropy Z * (entropy (pair Z Z') - entropy Z) *
          (entropy Z' * (entropy (pair Z Z') - entropy Z'))) ≤
      entropy (pair Z Z') * ⟪info X Z, info X Z'⟫ := by
  have hJ : DependsOnFinite (pair Z Z') := hZ.prodMk hZ'
  have nx : ‖info X Z‖ ^ 2 = entropy Z := ModP.norm_info_sq hZ
  have nz : ‖info X Z'‖ ^ 2 = entropy Z' := ModP.norm_info_sq hZ'
  have nj : ‖info X (pair Z Z')‖ ^ 2 = entropy (pair Z Z') := ModP.norm_info_sq hJ
  have hx : ‖info X Z‖ ^ 2 ≤ ⟪info X (pair Z Z'), info X Z⟫ :=
    norm_sq_le_inner_info hJ (factorsThrough_pair_left Z Z')
  have hz : ‖info X Z'‖ ^ 2 ≤ ⟪info X (pair Z Z'), info X Z'⟫ :=
    norm_sq_le_inner_info hJ (factorsThrough_pair_right Z Z')
  have H0 : 0 ≤ entropy Z := nx ▸ sq_nonneg _
  have H0' : 0 ≤ entropy Z' := nz ▸ sq_nonneg _
  have HJ : entropy Z ≤ entropy (pair Z Z') :=
    entropy_le_of_factorsThrough hJ (factorsThrough_pair_left Z Z')
  have HJ' : entropy Z' ≤ entropy (pair Z Z') :=
    entropy_le_of_factorsThrough hJ (factorsThrough_pair_right Z Z')
  have key := neg_sqrt_mul_le_of_forall
    (A := entropy Z * (entropy (pair Z Z') - entropy Z))
    (B := entropy Z' * (entropy (pair Z Z') - entropy Z'))
    (c := entropy (pair Z Z') * ⟪info X Z, info X Z'⟫ - entropy Z * entropy Z')
    (mul_nonneg H0 (sub_nonneg.2 HJ)) (mul_nonneg H0' (sub_nonneg.2 HJ')) fun a b ha hb => by
      have form := inner_combination_sq_le (info X (pair Z Z')) (info X Z) (info X Z') hx hz
        ⟨a, ha⟩ ⟨b, hb⟩
      rw [nx, nz, nj] at form
      change (a * entropy Z + b * entropy Z') ^ 2 ≤ entropy (pair Z Z') *
        (a ^ 2 * entropy Z + b ^ 2 * entropy Z' + 2 * a * b * ⟪info X Z, info X Z'⟫) at form
      nlinarith [form]
  linarith

/-! ### The upper bound in the exact case -/

/-- **The upper bound, exact case.** Let `Z` be uniform, `Z'` local, and `W` a uniform function of
`Z'` that is independent of `Z`. Then `⟪𝓘(Z), 𝓘(Z')⟫ + H(W) ≤ H(Z')`. -/
theorem inner_info_add_entropy_le (hZ : Uniform Z) (hW : Uniform W) (indep : Independent Z W)
    (hZ' : DependsOnFinite Z') (hWZ' : W.FactorsThrough Z') :
    ⟪info X Z, info X Z'⟫ + entropy W ≤ entropy Z' := by
  have joint : Uniform (pair Z W) := indep.uniform_pair hZ hW
  have sees : entropy W ≤ ⟪info X Z', info X W⟫ :=
    ModP.norm_info_sq (X := X) hW.dependsOnFinite ▸ norm_sq_le_inner_info hZ' hWZ'
  calc ⟪info X Z, info X Z'⟫ + entropy W
    _ ≤ ⟪info X Z', info X Z⟫ + ⟪info X Z', info X W⟫ := by rw [inner_comm]; linarith
    _ ≤ ⟪info X Z', info X Z ∔ info X W⟫ := inner_add_inner_le ..
    _ = ⟪info X Z', info X (pair Z W)⟫ := by rw [info_pair indep]
    _ ≤ ⟪info X Z', info X Z'⟫ := joint.inner_info_le dependsOnVar_info hZ'
    _ = entropy Z' := by rw [inner_self, ModP.norm_info_sq hZ']

/-! ### The flat triangle -/

/-- **Equality is a flat triangle.** Let `Z`, `W` be independent and uniform, and let the uniform
`Z'` lie between them: `W` is a function of `Z'`, and `Z'` one of `(Z, W)`. Then
`⟪𝓘(Z), 𝓘(Z')⟫ = H(Z') - H(W)`, the mutual information of `Z` and `Z'`, if and only if the pair
`𝓘(Z), 𝓘(W)` splits `𝓘(Z')`. -/
theorem inner_info_eq_iff_splits (hZ : Uniform Z) (hW : Uniform W) (indep : Independent Z W)
    (hZ' : Uniform Z') (hWZ' : W.FactorsThrough Z') (hZ'J : Z'.FactorsThrough (pair Z W)) :
    ⟪info X Z, info X Z'⟫ = entropy Z' - entropy W ↔
      Splits (info X Z) (info X W) (info X Z') := by
  have joint : Uniform (pair Z W) := indep.uniform_pair hZ hW
  have nW : ‖info X W‖ ^ 2 = entropy W := ModP.norm_info_sq hW.dependsOnFinite
  have nZ' : ‖info X Z'‖ ^ 2 = entropy Z' := ModP.norm_info_sq hZ'.dependsOnFinite
  have small : ⟪info X Z', info X W⟫ = entropy W := by
    refine le_antisymm ?_ (nW ▸ norm_sq_le_inner_info hZ'.dependsOnFinite hWZ')
    have := hZ'.inner_info_le (X := X) (y := info X W) dependsOnVar_info hW.dependsOnFinite
    rwa [inner_self, nW, inner_comm] at this
  have whole : ⟪info X Z', info X Z ∔ info X W⟫ = entropy Z' := by
    rw [← info_pair indep]
    refine le_antisymm ?_ ?_
    · have := joint.inner_info_le (X := X) (y := info X Z') dependsOnVar_info hZ'.dependsOnFinite
      rwa [inner_self, nZ'] at this
    · have := norm_sq_le_inner_info (X := X) joint.dependsOnFinite hZ'J
      rwa [nZ', inner_comm] at this
  rw [Splits, whole, small, inner_comm (info X Z')]
  constructor <;> intro h <;> linarith

/-! ### The remainder -/

variable {Γ M M' : Type} [Fintype Γ] [Nonempty Γ] [Finite M] [Nonempty M] [Finite M']
  [Nonempty M']

/-- **The remainder.** Let `κ`, `κ'` be maps on a finite set `Γ` that together are injective, so
that `κ E` and `κ' E` determine a uniform `E`. Then the families `x = 𝓘(κ E)` and `z = 𝓘(κ' E)` have
`x ∔ z = r ∔ 𝓘` for a family `r` whose mass `⟪r, 𝓘⟫` is the mutual information
`H(κ) + H(κ') - log |Γ|`, and `2 ⟪x, z⟫ = ‖r‖² + ⟪r, 𝓘⟫`. So the pairing is the mutual information
if and only if `‖r‖²` equals the mass of `r`. -/
theorem exists_remainder (κ : Γ → M) (κ' : Γ → M') (inj : Injective fun d => (κ d, κ' d)) :
    ∃ r : CenteredFamily X Γ, r ∔ 1 = infoComp X κ ∔ infoComp X κ' ∧
      ⟪r, 1⟫ = univ.entropy κ + univ.entropy κ' - log (card Γ) ∧
      2 * ⟪infoComp X κ, infoComp X κ'⟫ = ‖r‖ ^ 2 + ⟪r, 1⟫ := by
  classical
  obtain ⟨_⟩ := nonempty_commRing Γ
  obtain ⟨_⟩ := nonempty_commRing M
  obtain ⟨_⟩ := nonempty_commRing M'
  -- Each family absorbs its own variable in `𝓘`, so the sum absorbs the pair, hence everything.
  have hx : LeAlong κ ((1 : ℝ≥0) • 1) (infoComp X κ) := by
    simpa using one_leAlong_infoComp (X := X) id κ
  have hz : LeAlong κ' ((1 : ℝ≥0) • 1) (infoComp X κ') := by
    simpa using one_leAlong_infoComp (X := X) id κ'
  have both : LeAlong (fun d => (κ d, κ' d)) ((1 : ℝ≥0) • 1) (infoComp X κ ∔ infoComp X κ') :=
    (hx.coneAdd_right _).prodMk (hz.coneAdd_left _)
  have above : (1 : ℝ≥0) • (1 : CenteredFamily X Γ) ≤ infoComp X κ ∔ infoComp X κ' :=
    both.of_factorsThrough (inj.factorsThrough _)
  obtain ⟨r, hr⟩ := exists_coneAdd_smul_one_eq above
  rw [one_smul] at hr
  have mass : ⟪r, 1⟫ + ‖(1 : CenteredFamily X Γ)‖ ^ 2 =
      ⟪infoComp X κ, 1⟫ + ⟪infoComp X κ', 1⟫ := by
    rw [← inner_self, ← inner_coneAdd_one, hr, inner_coneAdd_one]
  have norms : ‖r ∔ 1‖ ^ 2 = ‖infoComp X κ ∔ infoComp X κ'‖ ^ 2 := by rw [hr]
  rw [norm_coneAdd_sq, norm_coneAdd_sq] at norms
  have mx := inner_infoComp_one (X := X) κ
  have mz := inner_infoComp_one (X := X) κ'
  refine ⟨r, hr, ?_, ?_⟩
  · rw [mx, mz, norm_infoComp_sq, norm_infoComp_sq, norm_one_sq] at mass
    linarith
  · linarith

/-- The remainder is unique: adding `𝓘` is an isometry. -/
theorem remainder_unique {r r' : CenteredFamily X Γ} (h : r ∔ 1 = r' ∔ 1) : r = r' := by
  have same := dist_add_smul_one r r' 1
  rw [one_smul, h, dist_self] at same
  exact dist_eq_zero.1 same.symm

end ModP
