import AbsoluteShtuka.LFunctions.PeterssonLower

/-!
# Unfolding the strip `0 ≤ x < 1, y ≥ Y` into `Γ₀(M)\ℍ` when `Y > 1/M`

For `Y > 1/M` the strip `S_Y = {0 ≤ x < 1, y ≥ Y}` meets each `Γ₀(M)`-orbit at most once up to `±1`:
if `g ∈ Γ₀(M)` has `c ≠ 0` then `|c| ≥ M` and `Im(g z) ≤ 1/(c² Im z) ≤ 1/(M² Y) < Y`; if `c = 0`
then `g = ±Tⁿ` and the strip's width forces `n = 0`. Hence

  `∫_{S_Y} |f|² dx dy ≤ 2‖f‖²`        (`strip_le_two_petersson_of_lt`).

With Parseval on the strip (release `icoIci`) this turns the `L(Sym² E, 1)` input into a statement
about the coefficients alone: `Σ aₙ² e^(−4πnY)/(4πn) ≤ 2‖f‖²` (`coeffMass_le_two_petersson`).
So the Goldfeld–Hoffstein–Lieman lower bound is needed only in the form

  `RankinSelbergMass δ`:  `Σₙ aₙ² e^(−8πn/M)/(4πn) ≥ κ·M^(1−δ)`,

which is the smoothed Rankin–Selberg partial sum `≈ (M/8π)·L(Sym² E, 1)·(local factors)`.
`peterssonLowerBound_of_mass` proves `RankinSelbergMass δ ⇒ PeterssonLowerBound δ`, and
`szpiro_of_degree_mass` closes `degree bound + RankinSelbergMass ⇒ Szpiro`.
-/

namespace AbsoluteShtuka.LFunctions
open Corollaries Real MeasureTheory UpperHalfPlane CongruenceSubgroup ModularGroup
open scoped MatrixGroups ModularForm ENNReal

/-- Elements of `Γ₀(M)` moving a point of the strip `S_Y`, `Y > 1/M`, into `S_Y` are `±1`. -/
lemma gamma0_strip_eq_one_or_neg_one {M : ℕ} {Y : ℝ} (hY : 1 < (M : ℝ) * Y) {g : SL(2, ℤ)}
    (hg : g ∈ Gamma0 M) {z : ℍ} (hz : z ∈ toExtLeMatrix 1 Y) (hgz : g • z ∈ toExtLeMatrix 1 Y) :
    g = 1 ∨ g = -1 := by
  obtain ⟨hz0, hz1, hzY⟩ := hz
  obtain ⟨hgz0, hgz1, hgzY⟩ := hgz
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hYpos : 0 < Y := by
    by_contra h; push Not at h; nlinarith
  by_cases hc : g 1 0 = 0
  · have had := g.det_coe
    replace had : g 0 0 * g 1 1 = 1 := by rw [Matrix.det_fin_two, hc] at had; linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with (⟨ha, hd⟩ | ⟨ha, hd⟩)
    · have hT : g = T ^ g 0 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [ha, hc, hd, coe_T_zpow, show (1 : Fin (0 + 2)) = (1 : Fin 2) from rfl]
      generalize g 0 1 = b at hT ⊢
      have hre : (g • z).re = z.re + b := by
        rw [hT, re_T_zpow_smul]
      have hb : b = 0 := by
        have h1 : ((b : ℤ) : ℝ) < 1 := by linarith
        have h2 : (-1 : ℝ) < ((b : ℤ) : ℝ) := by linarith
        have h1' : b < 1 := by exact_mod_cast h1
        have h2' : -1 < b := by exact_mod_cast h2
        omega
      left; rw [hT, hb, zpow_zero]
    · have hT : g = -T ^ (-(g 0 1)) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [ha, hc, hd, coe_T_zpow, show (1 : Fin (0 + 2)) = (1 : Fin 2) from rfl]
      generalize g 0 1 = b at hT ⊢
      have hre : (g • z).re = z.re + ((-b : ℤ) : ℝ) := by
        rw [hT, SL_neg_smul, re_T_zpow_smul]
      have hb : b = 0 := by
        have h1 : ((-b : ℤ) : ℝ) < 1 := by linarith
        have h2 : (-1 : ℝ) < ((-b : ℤ) : ℝ) := by linarith
        have h1' : -b < 1 := by exact_mod_cast h1
        have h2' : -1 < -b := by exact_mod_cast h2
        omega
      right; rw [hT, hb, neg_zero, zpow_zero]
  · exfalso
    have hdvd : (M : ℤ) ∣ g 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg)
    have hcM : (M : ℝ) ≤ |((g 1 0 : ℤ) : ℝ)| := by
      have : (M : ℤ) ≤ |g 1 0| := Int.le_of_dvd (abs_pos.mpr hc) ((dvd_abs _ _).mpr hdvd)
      rw [← Int.cast_abs]
      exact_mod_cast this
    have hzim : 0 < z.im := z.im_pos
    have hden := z.c_mul_im_sq_le_normSq_denom g
    have hpos := normSq_denom_pos (g : GL (Fin 2) ℝ) z.im_ne_zero
    have him : (g • z).im = z.im / Complex.normSq (denom g z) := ModularGroup.im_smul_eq_div_normSq g z
    have hc' : ((g : GL (Fin 2) ℝ) 1 0) = ((g 1 0 : ℤ) : ℝ) := by simp
    rw [hc'] at hden
    -- (c·y)² ≥ (M·Y)·(M·y) > M·y ≥ ... ⇒ Im(gz) < Y
    have hcy : ((M : ℝ) * z.im) ^ 2 ≤ Complex.normSq (denom g z) := by
      refine le_trans ?_ hden
      rw [mul_pow, mul_pow, ← sq_abs ((g 1 0 : ℤ) : ℝ)]
      gcongr
    have hlt : (g • z).im < Y := by
      rw [him, div_lt_iff₀ hpos]
      have hMY : Y ≤ z.im := hzY
      have : z.im < Y * ((M : ℝ) * z.im) ^ 2 := by
        have h1 : 1 < ((M : ℝ) * Y) * ((M : ℝ) * z.im) := by
          have : (M : ℝ) * Y ≤ (M : ℝ) * z.im := mul_le_mul_of_nonneg_left hMY hM0
          nlinarith
        nlinarith
      nlinarith
    linarith

open Classical in
/-- The pointwise fibre count behind the unfolding. -/
lemma fibre_count_le_two {M : ℕ} {Y : ℝ} (hY : 1 < (M : ℝ) * Y) (w : ℍ)
    (σ : SL(2, ℤ) ⧸ Gamma0 M) :
    ∑' γ : SL(2, ℤ), (if (QuotientGroup.mk γ⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) = σ ∧
      γ • w ∈ toExtLeMatrix 1 Y then (1 : ℝ≥0∞) else 0) ≤ 2 := by
  by_cases hex : ∃ γ₀ : SL(2, ℤ), (QuotientGroup.mk γ₀⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) = σ ∧
      γ₀ • w ∈ toExtLeMatrix 1 Y
  · obtain ⟨γ₀, hq₀, hS₀⟩ := hex
    calc ∑' γ : SL(2, ℤ), (if (QuotientGroup.mk γ⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) = σ ∧
          γ • w ∈ toExtLeMatrix 1 Y then (1 : ℝ≥0∞) else 0)
        ≤ ∑' γ : SL(2, ℤ), ((if γ = γ₀ then (1 : ℝ≥0∞) else 0) + (if γ = -γ₀ then 1 else 0)) := by
          refine ENNReal.tsum_le_tsum fun γ => ?_
          by_cases hP : (QuotientGroup.mk γ⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) = σ ∧
              γ • w ∈ toExtLeMatrix 1 Y
          · obtain ⟨hq, hS⟩ := hP
            have hmem : γ * γ₀⁻¹ ∈ Gamma0 M := by
              have := QuotientGroup.eq.mp (hq.trans hq₀.symm)
              simpa using this
            have hact : (γ * γ₀⁻¹) • (γ₀ • w) = γ • w := by
              rw [smul_smul, inv_mul_cancel_right]
            rw [if_pos ⟨hq, hS⟩]
            rcases gamma0_strip_eq_one_or_neg_one hY hmem hS₀ (hact ▸ hS) with h' | h'
            · have : γ = γ₀ := mul_inv_eq_one.mp h'
              rw [if_pos this]; exact le_self_add
            · have : γ = -γ₀ := by
                have := congrArg (· * γ₀) h'
                simpa using this
              rw [if_pos this]; exact le_add_self
          · rw [if_neg hP]; exact bot_le
      _ = 2 := by
          rw [ENNReal.tsum_add, tsum_ite_eq, tsum_ite_eq]; norm_num
  · push Not at hex
    have : ∀ γ : SL(2, ℤ), (if (QuotientGroup.mk γ⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) = σ ∧
        γ • w ∈ toExtLeMatrix 1 Y then (1 : ℝ≥0∞) else 0) = 0 := by
      intro γ; rw [if_neg]; rintro ⟨h1, h2⟩; exact hex γ h1 h2
    refine le_trans (le_of_eq (tsum_congr this)) ?_
    simp

lemma slash_eq_out {M : ℕ} (f : CuspForm (Gamma0 M) 2) (γ : SL(2, ℤ)) :
    (f : ℍ → ℂ) ∣[(2 : ℤ)] ((QuotientGroup.mk γ⁻¹ : SL(2, ℤ) ⧸ Gamma0 M).out)⁻¹ =
      (f : ℍ → ℂ) ∣[(2 : ℤ)] γ := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (Gamma0 M) γ⁻¹
  rw [hh, mul_inv_rev, inv_inv, SlashAction.slash_mul, slash_gamma0_eq f (inv_mem h.2)]

lemma measurableSet_strip (Y : ℝ) : MeasurableSet (toExtLeMatrix 1 Y) := by
  have h1 : MeasurableSet {τ : ℍ | 0 ≤ τ.re} := (isClosed_le continuous_const continuous_re).measurableSet
  have h2 : MeasurableSet {τ : ℍ | τ.re < 1} := (isOpen_lt continuous_re continuous_const).measurableSet
  have h3 : MeasurableSet {τ : ℍ | Y ≤ τ.im} := (isClosed_le continuous_const continuous_im).measurableSet
  exact h1.inter (h2.inter h3)

lemma measurableSet_strip_preimage (Y : ℝ) (γ : SL(2, ℤ)) :
    MeasurableSet {τ : ℍ | γ • τ ∈ toExtLeMatrix 1 Y} :=
  (measurableSet_strip Y).preimage (continuous_const_smul (γ : GL (Fin 2) ℝ)).measurable

lemma continuous_slash {M : ℕ} (f : CuspForm (Gamma0 M) 2) (γ : SL(2, ℤ)) :
    Continuous ((f : ℍ → ℂ) ∣[(2 : ℤ)] γ) := by
  rw [ModularForm.SL_slash]
  exact ((ModularFormClass.holo f).slash 2 _).continuous

lemma aemeasurable_sq {G : ℍ → ℂ} (hG : Continuous G) (s : Set ℂ) (hs : s ⊆ Set.range ((↑) : ℍ → ℂ)) :
    AEMeasurable (fun z : ℂ => ‖G (ofComplex z)‖ₑ ^ 2) (volume.restrict s) := by
  have hcont : ContinuousOn (fun z : ℂ => G (ofComplex z)) (Set.range ((↑) : ℍ → ℂ)) :=
    hG.comp_continuousOn (ofComplex.continuousOn.mono (by simp [ofComplex]))
  exact ((hcont.aemeasurable measurableEmbedding_coe.measurableSet_range).mono_measure
    (Measure.restrict_mono hs le_rfl)).enorm.pow_const 2

open Classical in
/-- **Strip unfolding.** For `Y > 1/M`, `∫_{0 ≤ x < 1, y ≥ Y} |f|² dx dy ≤ 2‖f‖²`. -/
theorem strip_le_two_petersson_of_lt {M : ℕ} (hM : 1 ≤ M) (f : CuspForm (Gamma0 M) 2) {Y : ℝ}
    (hY : 1 < (M : ℝ) * Y) :
    ofComplexInProof_3 (f : ℍ → ℂ) (toExtLeMatrix 1 Y) ≤ 2 * ENNReal.ofReal (modularGroupOut f) := by
  have : Countable (SL(2, ℤ) ⧸ Gamma0 M) := Quotient.countable
  set S := toExtLeMatrix 1 Y with hSdef
  let B : SL(2, ℤ) → Set ℍ := fun γ => {τ | γ • τ ∈ S}
  let H : SL(2, ℤ) ⧸ Gamma0 M → ℍ → ℂ := fun σ => (f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹
  have hB : ∀ γ, MeasurableSet (B γ) := measurableSet_strip_preimage Y
  have hfd' : MeasurableSet (((↑) : ℍ → ℂ) '' ModularGroup.fd) := measurableSetModularGroup
  have hB' : ∀ γ, MeasurableSet (((↑) : ℍ → ℂ) '' B γ) := fun γ =>
    measurableEmbedding_coe.measurableSet_image.mpr (hB γ)
  have hfdsub : ((↑) : ℍ → ℂ) '' ModularGroup.fd ⊆ Set.range ((↑) : ℍ → ℂ) := Set.image_subset_range _ _
  -- cover
  have hcover : S ⊆ ⋃ γ : SL(2, ℤ), (fun τ : ℍ => γ • τ) '' (ModularGroup.fd ∩ B γ) := by
    intro τ hτ
    obtain ⟨g, hg⟩ := exists_smul_mem_fd τ
    refine Set.mem_iUnion.mpr ⟨g⁻¹, g • τ, ⟨hg, ?_⟩, ?_⟩
    · show g⁻¹ • g • τ ∈ S
      rwa [inv_smul_smul]
    · show g⁻¹ • g • τ = τ
      rw [inv_smul_smul]
  have step1 : ofComplexInProof_3 (f : ℍ → ℂ) S ≤
      ∑' γ : SL(2, ℤ), ofComplexInProof_3 ((f : ℍ → ℂ) ∣[(2 : ℤ)] γ) (ModularGroup.fd ∩ B γ) := by
    calc ofComplexInProof_3 (f : ℍ → ℂ) S
        ≤ ofComplexInProof_3 (f : ℍ → ℂ)
            (⋃ γ : SL(2, ℤ), (fun τ : ℍ => γ • τ) '' (ModularGroup.fd ∩ B γ)) := by
          unfold ofComplexInProof_3
          exact lintegral_mono_set (Set.image_mono hcover)
      _ ≤ ∑' γ : SL(2, ℤ), ofComplexInProof_3 (f : ℍ → ℂ)
            ((fun τ : ℍ => γ • τ) '' (ModularGroup.fd ∩ B γ)) := by
          unfold ofComplexInProof_3
          rw [Set.image_iUnion]
          exact lintegral_iUnion_le _ _
      _ = ∑' γ : SL(2, ℤ), ofComplexInProof_3 ((f : ℍ → ℂ) ∣[(2 : ℤ)] γ) (ModularGroup.fd ∩ B γ) := by
          refine tsum_congr fun γ => ?_
          rw [injOnOfComplex _ _ _ (measurableEmbedding_coe.measurableSet_image.mpr
            (measurableSetModularGroup_2.inter (hB γ)))]
  -- each piece as an indicator integral over fd
  have step2 : ∀ γ : SL(2, ℤ), ofComplexInProof_3 ((f : ℍ → ℂ) ∣[(2 : ℤ)] γ) (ModularGroup.fd ∩ B γ) =
      ∫⁻ z in ((↑) : ℍ → ℂ) '' ModularGroup.fd, (((↑) : ℍ → ℂ) '' B γ).indicator
        (fun z => ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] γ) (ofComplex z)‖ₑ ^ 2) z := by
    intro γ
    rw [lintegral_indicator (hB' γ), Measure.restrict_restrict (hB' γ), ofComplexInProof_3,
      Set.image_inter UpperHalfPlane.coe_injective, Set.inter_comm]
  have step3 : ∑' γ : SL(2, ℤ), ofComplexInProof_3 ((f : ℍ → ℂ) ∣[(2 : ℤ)] γ) (ModularGroup.fd ∩ B γ) =
      ∫⁻ z in ((↑) : ℍ → ℂ) '' ModularGroup.fd, ∑' γ : SL(2, ℤ), (((↑) : ℍ → ℂ) '' B γ).indicator
        (fun z => ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] γ) (ofComplex z)‖ₑ ^ 2) z := by
    simp_rw [step2]
    exact (lintegral_tsum fun γ =>
      (aemeasurable_sq (continuous_slash f γ) _ hfdsub).indicator (hB' γ)).symm
  -- pointwise fibre bound
  have step4 : ∀ z ∈ ((↑) : ℍ → ℂ) '' ModularGroup.fd,
      ∑' γ : SL(2, ℤ), (((↑) : ℍ → ℂ) '' B γ).indicator
        (fun z => ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] γ) (ofComplex z)‖ₑ ^ 2) z ≤
      2 * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, ‖H σ (ofComplex z)‖ₑ ^ 2 := by
    rintro _ ⟨w, -, rfl⟩
    have hind : ∀ γ : SL(2, ℤ), (((↑) : ℍ → ℂ) '' B γ).indicator
        (fun z => ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] γ) (ofComplex z)‖ₑ ^ 2) (w : ℂ) =
        ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, (if (QuotientGroup.mk γ⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) = σ ∧
          γ • w ∈ S then (1 : ℝ≥0∞) else 0) * ‖H σ (ofComplex (w : ℂ))‖ₑ ^ 2 := by
      intro γ
      by_cases hw : γ • w ∈ S
      · have hmem : (w : ℂ) ∈ ((↑) : ℍ → ℂ) '' B γ := ⟨w, hw, rfl⟩
        rw [Set.indicator_of_mem hmem]
        simp only [hw, and_true]
        rw [tsum_eq_single (QuotientGroup.mk γ⁻¹ : SL(2, ℤ) ⧸ Gamma0 M)]
        · simp [H, slash_eq_out]
        · intro σ hσ; simp [Ne.symm hσ]
      · have hmem : (w : ℂ) ∉ ((↑) : ℍ → ℂ) '' B γ := by
          rwa [Function.Injective.mem_set_image UpperHalfPlane.coe_injective]
        rw [Set.indicator_of_notMem hmem]
        symm
        simp only [hw, and_false, if_false, zero_mul, tsum_zero]
    simp_rw [hind]
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_right]
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun σ => mul_le_mul_left (fibre_count_le_two hY w σ) _
  calc ofComplexInProof_3 (f : ℍ → ℂ) S
      ≤ ∫⁻ z in ((↑) : ℍ → ℂ) '' ModularGroup.fd, ∑' γ : SL(2, ℤ), (((↑) : ℍ → ℂ) '' B γ).indicator
          (fun z => ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] γ) (ofComplex z)‖ₑ ^ 2) z := step3 ▸ step1
    _ ≤ ∫⁻ z in ((↑) : ℍ → ℂ) '' ModularGroup.fd,
          2 * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, ‖H σ (ofComplex z)‖ₑ ^ 2 :=
        setLIntegral_mono' hfd' step4
    _ = 2 * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, ofComplexInProof_3 (H σ) ModularGroup.fd := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_tsum fun σ =>
          aemeasurable_sq (continuous_slash f _) _ hfdsub]
        rfl
    _ = 2 * ENNReal.ofReal (modularGroupOut f) := by
        rw [(cuspFormENNReal M f hM).1]

/-- **Coefficient mass ≤ 2‖f‖²** for every `Y > 1/M` (Parseval on the unfolded strip). -/
theorem coeffMass_le_two_petersson {M : ℕ} (hM : 1 ≤ M) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : QExpansionCoeffCondition f a) (ha0 : a 0 = 0) {Y : ℝ} (hY : 1 < (M : ℝ) * Y) :
    ∑' n : ℕ, ENNReal.ofReal ((a n : ℝ) ^ 2 * exp (-4 * π * n * Y) / (4 * π * n)) ≤
      2 * ENNReal.ofReal (modularGroupOut f) := by
  have hYpos : 0 < Y := by
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    by_contra h; push Not at h; nlinarith
  have hΓ : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  have hsum : ∀ τ : ℍ, HasSum (fun n : ℕ => ((a n : ℤ) : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      ((f : ℍ → ℂ) τ) := by
    intro τ
    have := ModularForm.hasSum_qExpansion f one_pos hΓ τ
    simpa [hf _] using this
  obtain ⟨hPar, -⟩ := icoIci (f : ℍ → ℂ) 1 Y (fun n => (a n : ℂ)) one_pos hYpos
    (by simp [ha0]) hsum
  refine le_trans (le_of_eq ?_) (hPar ▸ strip_le_two_petersson_of_lt hM f hY)
  refine tsum_congr fun n => ?_
  congr 1
  simp [Complex.norm_intCast, sq_abs]

/-- **The `L(Sym² E, 1)` input as a coefficient statement**: the smoothed Rankin–Selberg mass
`Σ aₙ² e^(−8πn/M)/(4πn)` is at least `κ·M^(1−δ)`. Classically `≈ (M/8π)·L(Sym² E, 1)` up to
local factors at bad primes, so this is GHL's `L(Sym² E, 1) ≫ M^(−δ)`. -/
def RankinSelbergMass (δ : ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
    IsGloballyMinimalCastRingHom W L f →
      ENNReal.ofReal (κ * (M : ℝ) ^ (1 - δ)) ≤ ∑' n : ℕ,
        ENNReal.ofReal (((W.baseChange ℚ).LFunction n : ℝ) ^ 2 * exp (-8 * π * n / M) / (4 * π * n))

/-- `RankinSelbergMass δ ⇒ PeterssonLowerBound δ` (unconditional unfolding, `Y = 2/M`). -/
theorem peterssonLowerBound_of_mass {δ : ℝ} (h : RankinSelbergMass δ) : PeterssonLowerBound δ := by
  obtain ⟨κ, hκ, hmass⟩ := h
  refine ⟨κ / 2, by positivity, fun W L M f hW => ?_⟩
  have hW' := hW
  obtain ⟨hΔ, hmin, -, hM, hq⟩ := hW'
  have hP := baseChangeLFunction W hΔ hmin
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hY : 1 < (M : ℝ) * (2 / M) := by rw [mul_div_cancel₀ _ hMpos.ne']; norm_num
  have hc := coeffMass_le_two_petersson hM f _ hq hP.1 hY
  have heq : ∀ n : ℕ, exp (-4 * π * n * (2 / M)) = exp (-8 * π * n / M) := fun n => by
    congr 1; field_simp; ring
  simp_rw [heq] at hc
  have h2 := (hmass W L M f hW).trans hc
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)] at h2
  have hpos : 0 < κ * (M : ℝ) ^ (1 - δ) := by positivity
  rcases ENNReal.ofReal_le_ofReal_iff'.mp h2 with h | h
  · have : κ / 2 * (M : ℝ) ^ (1 - δ) = κ * (M : ℝ) ^ (1 - δ) / 2 := by ring
    rw [this]; linarith
  · linarith

/-- **Degree bound + Rankin–Selberg mass ⇒ modified Szpiro.** The only non-release input left in the
Frey triangle is the coefficient inequality `RankinSelbergMass δ`. -/
theorem szpiro_of_degree_mass {δ C : ℝ} (hdeg : DegreeBoundAt δ C) (hmass : RankinSelbergMass δ) :
    ∃ K : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
      IsGloballyMinimalCastRingHom W L f →
        maxInProof_4 (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ) ≤
          K * (M : ℝ) ^ (1 + 2 * δ) * (1 + log (maxInProof_4 (W.map (Int.castRingHom ℂ)))) :=
  szpiro_of_degree hdeg (peterssonLowerBound_of_mass hmass)

end AbsoluteShtuka.LFunctions
