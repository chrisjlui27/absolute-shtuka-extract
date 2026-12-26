import AbsoluteShtuka.LFunctions.Converse

/-!
# An unconditional Petersson lower bound, and the converse at every exponent

`Converse.lean` proves `degree bound + ‖f‖² ≥ κ·M^(1−δ) ⇒ Szpiro`, with the Petersson lower
bound (the `L(Sym² E, 1)` input, Goldfeld–Hoffstein–Lieman) as a hypothesis.

Here:

* `petersson_ge_const` — **unconditional**: `‖f‖² ≥ e^(−4π)/(8π)` for every weight-2 cusp form on
  `Γ₀(M)` whose q-expansion is an elliptic curve's `aₙ` (only `a₁ = 1` is used). Proof: the strip
  `0 ≤ x < 1, y ≥ 1` is covered by `fd ∪ T·fd`, each translate's integral is at most `‖f‖²`
  (coset unfolding, release `ofComplexInProof_4`), and Parseval on the strip (release `icoIci`)
  gives `Σ |aₙ|² e^(−4πn)/(4πn) ≥ e^(−4π)/(4π)`.
* `szpiro_of_degree_exp` — the converse at any Petersson exponent `θ`:
  `deg ≤ C·M^(2+δ)` and `‖f‖² ≥ κ·M^θ` give `H^(1/6) ≤ K·M^(2+δ−θ)·(1 + log H)`.
  GHL is the case `θ = 1 − δ` (Szpiro exponent `6 + O(δ)`); the unconditional bound is `θ = 0`.
* `szpiro_of_abc_via_degree` — the full Frey round trip with no hypothesis beyond modularity:
  compiled abc ⇒ degree bound ⇒ (with `θ = 0`) `H^(1/6) ≤ K·M^(2+δ)·(1 + log H)`, i.e. Szpiro with
  exponent `12 + 6δ`. The gap `12 → 6` is exactly `L(Sym² E, 1) ≫ M^(−δ)`.
-/

namespace AbsoluteShtuka.LFunctions
open Corollaries Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

lemma slash_gamma0_eq {M : ℕ} (f : CuspForm (Gamma0 M) 2) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 M) : (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)

/-- The release's coset unfolding `‖f‖² = Σ_σ ∫_fd |f|σ⁻¹|²`, proved in the release. -/
theorem cuspFormENNReal : CuspFormENNRealCondition := ofComplexInProof_4 icoIci injOnOfComplex

/-- Every `fd`-integral of a slash of `f` is at most `‖f‖²`. -/
lemma fd_integral_le {M : ℕ} (hM : 1 ≤ M) (f : CuspForm (Gamma0 M) 2) (γ : SL(2, ℤ)) :
    ofComplexInProof_3 ((f : ℍ → ℂ) ∣[(2 : ℤ)] γ) ModularGroup.fd ≤
      ENNReal.ofReal (modularGroupOut f) := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (Gamma0 M) γ⁻¹
  have e : (f : ℍ → ℂ) ∣[(2 : ℤ)] ((QuotientGroup.mk γ⁻¹ : SL(2, ℤ) ⧸ Gamma0 M).out)⁻¹ =
      (f : ℍ → ℂ) ∣[(2 : ℤ)] γ := by
    rw [hh, mul_inv_rev, inv_inv, SlashAction.slash_mul, slash_gamma0_eq f (inv_mem h.2)]
  rw [(cuspFormENNReal M f hM).1, ← e]
  exact ENNReal.le_tsum (f := fun σ : SL(2, ℤ) ⧸ Gamma0 M =>
    ofComplexInProof_3 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd) _

/-- The unit strip above height 1 lies in `fd ∪ T·fd`. -/
lemma strip_subset_fd_union :
    toExtLeMatrix 1 1 ⊆ ⋃ j : Fin 2,
      (fun τ : ℍ => ModularGroup.T ^ (j : ℤ) • τ) '' ModularGroup.fd := by
  intro τ hτ
  obtain ⟨h0, h1, hy⟩ := hτ
  by_cases hx : τ.re ≤ 1 / 2
  · refine Set.mem_iUnion.mpr ⟨0, τ, ⟨?_, ?_⟩, by simp⟩
    · rw [Complex.normSq_apply, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]; nlinarith
    · rw [abs_le]; constructor <;> linarith
  · push Not at hx
    refine Set.mem_iUnion.mpr ⟨1, ModularGroup.T ^ (-1 : ℤ) • τ, ⟨?_, ?_⟩, ?_⟩
    · have hre : (ModularGroup.T ^ (-1 : ℤ) • τ).re = τ.re - 1 := by
        rw [ModularGroup.re_T_zpow_smul]; push_cast; ring
      have him : (ModularGroup.T ^ (-1 : ℤ) • τ).im = τ.im := ModularGroup.im_T_zpow_smul _ _
      rw [Complex.normSq_apply, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re, him, hre]
      nlinarith
    · have hre : (ModularGroup.T ^ (-1 : ℤ) • τ).re = τ.re - 1 := by
        rw [ModularGroup.re_T_zpow_smul]; push_cast; ring
      rw [hre, abs_le]; constructor <;> linarith
    · change ModularGroup.T ^ (((1 : Fin 2) : ℕ) : ℤ) • ModularGroup.T ^ (-1 : ℤ) • τ = τ
      rw [smul_smul, ← zpow_add]; simp

/-- `∫_{unit strip, y ≥ 1} |f|² ≤ 2‖f‖²`. -/
lemma strip_le_two_petersson {M : ℕ} (hM : 1 ≤ M) (f : CuspForm (Gamma0 M) 2) :
    ofComplexInProof_3 (f : ℍ → ℂ) (toExtLeMatrix 1 1) ≤ 2 * ENNReal.ofReal (modularGroupOut f) := by
  calc ofComplexInProof_3 (f : ℍ → ℂ) (toExtLeMatrix 1 1)
      ≤ ofComplexInProof_3 (f : ℍ → ℂ) (⋃ j : Fin 2,
          (fun τ : ℍ => ModularGroup.T ^ (j : ℤ) • τ) '' ModularGroup.fd) := by
        unfold ofComplexInProof_3
        exact lintegral_mono_set (Set.image_mono strip_subset_fd_union)
    _ ≤ ∑ j : Fin 2, ofComplexInProof_3 (f : ℍ → ℂ)
          ((fun τ : ℍ => ModularGroup.T ^ (j : ℤ) • τ) '' ModularGroup.fd) := by
        unfold ofComplexInProof_3
        rw [Set.image_iUnion]
        refine (lintegral_iUnion_le _ _).trans ?_
        rw [tsum_fintype]
    _ ≤ ∑ _j : Fin 2, ENNReal.ofReal (modularGroupOut f) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← injOnOfComplex _ _ _ measurableSetModularGroup]
        exact fd_integral_le hM f _
    _ = 2 * ENNReal.ofReal (modularGroupOut f) := by simp

/-- **Unconditional Petersson lower bound.** If `f` has integer q-coefficients `a` with `a 0 = 0`
and `a 1 = 1`, then `‖f‖² ≥ e^(−4π)/(8π)`. -/
theorem petersson_ge_const {M : ℕ} (hM : 1 ≤ M) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : QExpansionCoeffCondition f a) (ha0 : a 0 = 0) (ha1 : a 1 = 1) :
    exp (-4 * π) / (8 * π) ≤ modularGroupOut f := by
  have hΓ : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  have hsum : ∀ τ : ℍ, HasSum (fun n : ℕ => ((a n : ℤ) : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      ((f : ℍ → ℂ) τ) := by
    intro τ
    have := ModularForm.hasSum_qExpansion f one_pos hΓ τ
    simpa [hf _] using this
  obtain ⟨hPar, -⟩ := icoIci (f : ℍ → ℂ) 1 1 (fun n => (a n : ℂ)) one_pos one_pos
    (by simp [ha0]) hsum
  have hterm : ENNReal.ofReal (exp (-4 * π) / (4 * π)) ≤
      ofComplexInProof_3 (f : ℍ → ℂ) (toExtLeMatrix 1 1) := by
    rw [hPar]
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum 1)
    congr 1
    simp [ha1]
  have h2 := hterm.trans (strip_le_two_petersson hM f)
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)] at h2
  rcases (ENNReal.ofReal_le_ofReal_iff'.mp h2) with h | h
  · have : exp (-4 * π) / (8 * π) = exp (-4 * π) / (4 * π) / 2 := by
      rw [div_div]; ring_nf
    rw [this]; linarith
  · exfalso
    have : 0 < exp (-4 * π) / (4 * π) := by positivity
    linarith

/-- The Petersson lower bound at exponent `θ`: `‖f‖² ≥ κ·M^θ`. GHL is `θ = 1 − δ`. -/
def PeterssonLowerBoundExp (θ : ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
    IsGloballyMinimalCastRingHom W L f → κ * (M : ℝ) ^ θ ≤ modularGroupOut f

lemma peterssonLowerBound_iff (δ : ℝ) : PeterssonLowerBound δ ↔ PeterssonLowerBoundExp (1 - δ) :=
  Iff.rfl

/-- **Unconditional**: the Petersson lower bound holds at exponent `θ = 0`. -/
theorem peterssonLowerBoundExp_zero : PeterssonLowerBoundExp 0 := by
  refine ⟨exp (-4 * π) / (8 * π), by positivity, fun W L M f h => ?_⟩
  obtain ⟨hΔ, hmin, -, hM, hq⟩ := h
  have hP := baseChangeLFunction W hΔ hmin
  rw [rpow_zero, mul_one]
  exact petersson_ge_const hM f _ hq hP.1 hP.2.1

/-- **The converse at Petersson exponent `θ`.** `deg ≤ C·M^(2+δ)` and `‖f‖² ≥ κ·M^θ` give
`max(|c₄|³, c₆²)^(1/6) ≤ K·M^(2+δ−θ)·(1 + log max(|c₄|³, c₆²))`. -/
theorem szpiro_of_degree_exp {δ C θ : ℝ} (hdeg : DegreeBoundAt δ C) (hP : PeterssonLowerBoundExp θ) :
    ∃ K : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
      IsGloballyMinimalCastRingHom W L f →
        maxInProof_4 (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ) ≤
          K * (M : ℝ) ^ (2 + δ - θ) * (1 + log (maxInProof_4 (W.map (Int.castRingHom ℂ)))) := by
  obtain ⟨κ, hκ, hPet⟩ := hP
  obtain ⟨C₀, hC₀⟩ := addIdentityLinearCombination
  refine ⟨C * C₀ / (4 * π ^ 2 * κ), fun W L M f h => ?_⟩
  have h' := h
  obtain ⟨hΔ, hmin, hL, hM, hq⟩ := h'
  obtain ⟨c, D, hc, hlat, hD, hDle⟩ := hdeg W L M f h
  set Wc := W.map (Int.castRingHom ℂ) with hWc
  set H := maxInProof_4 Wc with hH
  have hΔc : Wc.Δ ≠ 0 := by
    rw [hWc, WeierstrassCurve.map_Δ]; simpa using hΔ
  have hΔ1 : 1 ≤ ‖Wc.Δ‖ := by
    rw [hWc, WeierstrassCurve.map_Δ]
    simp only [eq_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hΔ
  have hHΔ := maxInProof_4_gt_norm_disc Wc hΔc
  have hHpos : 0 < H := lt_trans (by linarith) hHΔ
  have ha1 : (W.baseChange ℚ).LFunction 1 ≠ 0 := by
    rw [(baseChangeLFunction W hΔ hmin).2.1]; exact one_ne_zero
  -- degree formula and area
  have hform := icoIci_6 M f _ c D L hM hc ha1 hq hlat hD
  have harea : curveArea Wc = starRingEndInProof L := corollariesInProof_500 Wc L hL
  have hAup := hC₀ Wc hΔc
  rw [harea] at hAup
  have hP0 := hPet W L M f h
  set A := starRingEndInProof L
  set P := modularGroupOut f
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hA0 : 0 ≤ A := abs_nonneg _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  -- log(H/|Δ|) ≤ log H and it is positive
  have hlogle : log (H / ‖Wc.Δ‖) ≤ log H :=
    log_le_log (div_pos hHpos (by linarith)) (div_le_self hHpos.le hΔ1)
  have hlogpos : 0 ≤ log (H / ‖Wc.Δ‖) :=
    log_nonneg ((one_le_div (by linarith)).2 hHΔ.le)
  -- 4π²κ M^(1−δ) ≤ D·A
  have hlow : 4 * π ^ 2 * (κ * (M : ℝ) ^ θ) ≤ D * A := by
    rw [hform]
    have hP' : 0 ≤ P := le_trans (by positivity) hP0
    have hc2 : (1 : ℝ) ≤ (c : ℝ) ^ 2 := one_le_pow₀ hc1
    have h1 : P ≤ (c : ℝ) ^ 2 * P := le_mul_of_one_le_left hP' hc2
    have h2 : κ * (M : ℝ) ^ θ ≤ (c : ℝ) ^ 2 * P := le_trans hP0 h1
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * π ^ 2)
    calc 4 * π ^ 2 * (κ * (M : ℝ) ^ θ) ≤ 4 * π ^ 2 * ((c : ℝ) ^ 2 * P) := h3
      _ = 4 * π ^ 2 * (c : ℝ) ^ 2 * P := by ring
  -- H^(1/6)·A ≤ C₀(1 + log H)
  have hHA : H ^ (1 / 6 : ℝ) * A ≤ C₀ * (1 + log H) := by
    have hcancel : H ^ (1 / 6 : ℝ) * H ^ (-(1 / 6) : ℝ) = 1 := by
      rw [← rpow_add hHpos]; norm_num
    have hC₀nn : 0 ≤ C₀ := by
      by_contra hneg
      push Not at hneg
      have : C₀ * H ^ (-(1 / 6 : ℝ)) * (1 + log (H / ‖Wc.Δ‖)) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg (rpow_pos_of_pos hHpos _)) (by linarith)
      have hApos : 0 < A := by
        have := hform; have hP' : 0 < P := lt_of_lt_of_le (by positivity) hP0
        by_contra hA; push Not at hA
        have hAz : A = 0 := le_antisymm hA hA0
        rw [hAz, mul_zero] at this
        have : (0 : ℝ) < 4 * π ^ 2 * (c : ℝ) ^ 2 * P := by positivity
        linarith
      linarith
    calc H ^ (1 / 6 : ℝ) * A
        ≤ H ^ (1 / 6 : ℝ) * (C₀ * H ^ (-(1 / 6) : ℝ) * (1 + log (H / ‖Wc.Δ‖))) :=
          mul_le_mul_of_nonneg_left hAup (rpow_nonneg hHpos.le _)
      _ = C₀ * (1 + log (H / ‖Wc.Δ‖)) * (H ^ (1 / 6 : ℝ) * H ^ (-(1 / 6) : ℝ)) := by ring
      _ = C₀ * (1 + log (H / ‖Wc.Δ‖)) := by rw [hcancel, mul_one]
      _ ≤ C₀ * (1 + log H) := mul_le_mul_of_nonneg_left (by linarith) hC₀nn
  -- assemble
  have hMd : (M : ℝ) ^ θ * (M : ℝ) ^ (2 + δ - θ) = (M : ℝ) ^ (2 + δ) := by
    rw [← rpow_add hMpos]; ring_nf
  have hMdpos : 0 < (M : ℝ) ^ θ := rpow_pos_of_pos hMpos _
  have hH6 : 0 ≤ H ^ (1 / 6 : ℝ) := rpow_nonneg hHpos.le _
  have hlogH : 0 ≤ 1 + log H := by
    have := log_nonneg (show (1 : ℝ) ≤ H by linarith); linarith
  have key : 4 * π ^ 2 * κ * (M : ℝ) ^ θ * H ^ (1 / 6 : ℝ) ≤
      C * C₀ * (M : ℝ) ^ (2 + δ) * (1 + log H) := by
    have h1 : 4 * π ^ 2 * (κ * (M : ℝ) ^ θ) * H ^ (1 / 6 : ℝ) ≤ D * A * H ^ (1 / 6 : ℝ) :=
      mul_le_mul_of_nonneg_right hlow hH6
    have h2 : (D : ℝ) * (A * H ^ (1 / 6 : ℝ)) ≤ C * (M : ℝ) ^ (2 + δ) * (C₀ * (1 + log H)) := by
      apply mul_le_mul hDle (by linarith [hHA, mul_comm A (H ^ (1 / 6 : ℝ))]) (by positivity)
      exact le_trans hD0 hDle
    nlinarith [h1, h2]
  have hden : 0 < 4 * π ^ 2 * κ := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hden]
  have := mul_le_mul_of_nonneg_right key (le_of_lt (rpow_pos_of_pos hMpos (2 + δ - θ)))
  rw [← hMd] at key
  nlinarith [key, hMdpos, hH6, hlogH, rpow_pos_of_pos hMpos (2 + δ - θ)]


/-- `Converse.szpiro_of_degree` is the case `θ = 1 − δ` (GHL). -/
example {δ C : ℝ} (hdeg : DegreeBoundAt δ C) (hP : PeterssonLowerBound δ) :=
  szpiro_of_degree_exp (θ := 1 - δ) hdeg hP

/-- **The Frey round trip with no L-value input** (modularity still a hypothesis, as in the
release): compiled abc ⇒ `deg φ ≤ C·M^(2+δ)` ⇒, with the unconditional `θ = 0` Petersson bound,
`max(|c₄|³, c₆²)^(1/6) ≤ K·M^(2+δ)·(1 + log max(|c₄|³, c₆²))`. -/
theorem szpiro_of_abc_via_degree (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
      IsGloballyMinimalCastRingHom W L f →
        maxInProof_4 (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ) ≤
          K * (M : ℝ) ^ (2 + δ) * (1 + log (maxInProof_4 (W.map (Int.castRingHom ℂ)))) := by
  obtain ⟨C, hC⟩ := modularDegree_le δ hδ
  obtain ⟨K, hK⟩ := szpiro_of_degree_exp (θ := 0) (C := C) hC peterssonLowerBoundExp_zero
  exact ⟨K, fun W L M f h => by simpa using hK W L M f h⟩

end AbsoluteShtuka.LFunctions
