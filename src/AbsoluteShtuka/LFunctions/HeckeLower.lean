import AbsoluteShtuka.LFunctions.StripUnfold
import AbsoluteShtuka.LFunctions.HeckeCount
import P.SzpiroConjecture.FixedLocusForms.NeZeroModularForm
import P.SzpiroConjecture.FixedLocusForms.MatrixDetFinTwo

/-!
# The Hecke-relation Petersson bound and Szpiro at exponent 9

`PeterssonLower.lean` proves `‖f‖² ≥ e^(−4π)/(8π)` (Petersson exponent `θ = 0`), which through the
compiled degree bound gives Szpiro at exponent `12 + 6δ`. Here we climb one rung:

* `cuspFormPrimeCondition` — the release's newform fact (`a(pn) = e·a(n)` for all `n` ⇒ `p ∣ M`)
  is **proved in the release** (`neZeroModularForm` from the trace identity `matrixDetFinTwo_2`);
  it was only never applied. Consequence: every prime `p ∤ M` is a good prime of `E`.
* `hecke_sq` — at a good prime the release's Hecke recursion gives `a_{p²} = a_p² − p`.
* `three_quarters_le` — so `a_p²/p + a_{p²}²/p² ≥ 3/4` (minimum of `x + (x − 1)²`).
* `goodPrimes_mul_le_petersson` — strip unfolding at `Y = 2/M` with `n ∈ {p, p²}`, `p ≤ √M`,
  `p ∤ M`: `(3e^(−8π)/(16π))·#{p ≤ √M, p ∤ M} ≤ 2‖f‖²`.
* `peterssonLowerBoundExp_half` — with Chebyshev's `π(x) ≫ x/log x` and `ω(M) ≤ log₂ M`
  (`HeckeCount.lean`): **`‖f‖² ≥ κ_ε·M^(1/2−ε)` for every `ε > 0`, unconditionally.**
* `szpiro_of_abc_via_degree_hecke` — compiled abc ⇒ degree bound ⇒
  `max(|c₄|³, c₆²)^(1/6) ≤ K·M^(3/2+δ+ε)·(1 + log max(|c₄|³, c₆²))`: Szpiro at exponent
  `9 + 6δ + 6ε`, modularity being a hypothesis as everywhere in the release.
-/

namespace AbsoluteShtuka.LFunctions
open Corollaries Real CongruenceSubgroup HeckeCount Finset
open scoped MatrixGroups ModularForm

/-- **The release's newform fact, discharged.** A weight-2 cusp form on `Γ₀(M)` with `a₁ ≠ 0`
whose coefficients satisfy `a(pn) = e·a(n)` for all `n` has `p ∣ M`. Proved in the release from the
`Γ₀(pM) → Γ₀(M)` trace identity; no statement of either edition applied it. -/
theorem cuspFormPrimeCondition : CuspFormPrimeCondition := neZeroModularForm matrixDetFinTwo_2

/-- `modularDegree_le_conductor` without its newform hypothesis: only Atkin–Lehner-form
modularity remains. -/
theorem modularDegree_le_conductor' (hMod : WeierstrassCurveCuspFormCondition_4) :
    WeierstrassCurveIsGloballyMinimal_25 ∧ WeierstrassCurveIsGloballyMinimal_27 :=
  modularDegree_le_conductor cuspFormPrimeCondition hMod

/-- Primes not dividing the level are good: if `p ∣ Δ` the recursion makes `a` multiplicative in
`p`, and the newform fact forces `p ∣ M`. -/
lemma not_dvd_disc_of_not_dvd_level {W : WeierstrassCurve ℤ} {M : ℕ} {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} {p : ℕ} (hE : PrimeCardZModCondition W a) (hf : QExpansionCoeffCondition f a)
    (hp : p.Prime) (hpM : ¬ p ∣ M) : ¬ (p : ℤ) ∣ W.Δ := by
  intro hΔ
  apply hpM
  obtain ⟨-, ha1, hrec⟩ := hE
  exact cuspFormPrimeCondition M p f a (cardZMod W p) hp hf (by rw [ha1]; exact one_ne_zero)
    fun n => by rw [hrec p n hp]; simp [corollariesInProof_16, hΔ]

/-- **Hecke relation at a good prime**: `a_{p²} = a_p² − p`. -/
lemma hecke_sq {W : WeierstrassCurve ℤ} {a : ℕ → ℤ} {p : ℕ} (hE : PrimeCardZModCondition W a)
    (hp : p.Prime) (hΔ : ¬ (p : ℤ) ∣ W.Δ) : a (p ^ 2) = a p ^ 2 - p := by
  obtain ⟨-, ha1, hrec⟩ := hE
  have h1 : a p = cardZMod W p := by
    have := hrec p 1 hp
    rw [mul_one] at this
    rw [this, ha1]
    simp [Nat.dvd_one, hp.ne_one]
  have h2 := hrec p p hp
  rw [pow_two, h2]
  simp [corollariesInProof_16, hΔ, Nat.div_self hp.pos, ha1, h1]
  ring

/-- `a_p²/p + (a_p² − p)²/p² ≥ 3/4`. -/
lemma three_quarters_le (x : ℤ) {p : ℝ} (hp : 0 < p) :
    3 / 4 ≤ (x : ℝ) ^ 2 / p + ((x : ℝ) ^ 2 - p) ^ 2 / p ^ 2 := by
  rw [div_add_div _ _ hp.ne' (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2 * (x : ℝ) ^ 2 - p), sq_nonneg p]

/-- The per-prime mass: at a good prime `p` with `p² ≤ M`, the `n = p` and `n = p²` terms of the
strip mass at `Y = 2/M` add up to at least `3e^(−8π)/(16π)`. -/
lemma pair_mass_ge {W : WeierstrassCurve ℤ} {a : ℕ → ℤ} {M p : ℕ} (hE : PrimeCardZModCondition W a)
    (hp : p.Prime) (hΔ : ¬ (p : ℤ) ∣ W.Δ) (hpM : p ^ 2 ≤ M) :
    3 * exp (-8 * π) / (16 * π) ≤
      (a p : ℝ) ^ 2 * exp (-4 * π * (p : ℝ) * (2 / M)) / (4 * π * p) +
      (a (p ^ 2) : ℝ) ^ 2 * exp (-4 * π * ((p ^ 2 : ℕ) : ℝ) * (2 / M)) / (4 * π * ((p ^ 2 : ℕ) : ℝ)) := by
  have hsq := hecke_sq hE hp hΔ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hMpos : (0 : ℝ) < M := by
    have : 0 < M := lt_of_lt_of_le (pow_pos hp.pos 2) hpM
    exact_mod_cast this
  have hpM' : (p : ℝ) ^ 2 ≤ M := by exact_mod_cast hpM
  -- both exponentials are at least e^(−8π)
  have hE2 : exp (-8 * π) ≤ exp (-4 * π * ((p ^ 2 : ℕ) : ℝ) * (2 / M)) := by
    apply exp_le_exp.mpr
    push_cast
    have : (p : ℝ) ^ 2 * (2 / M) ≤ 2 := by
      rw [mul_div_assoc', div_le_iff₀ hMpos]; nlinarith
    nlinarith [pi_pos]
  have hE1 : exp (-4 * π * ((p ^ 2 : ℕ) : ℝ) * (2 / M)) ≤ exp (-4 * π * (p : ℝ) * (2 / M)) := by
    apply exp_le_exp.mpr
    push_cast
    have h2M : 0 < 2 / (M : ℝ) := by positivity
    have : (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    nlinarith [pi_pos, mul_le_mul_of_nonneg_right this h2M.le]
  set e := exp (-8 * π)
  have he : 0 < e := exp_pos _
  have hx := three_quarters_le (a p) hp0
  rw [hsq]
  push_cast
  have hpi : 0 < π := pi_pos
  -- lower each term using the common exponential e
  have t1 : (a p : ℝ) ^ 2 / p * e / (4 * π) ≤
      (a p : ℝ) ^ 2 * exp (-4 * π * (p : ℝ) * (2 / M)) / (4 * π * p) := by
    rw [div_mul_eq_mul_div, div_div, mul_comm (p : ℝ) (4 * π)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (hE2.trans hE1) (sq_nonneg _)
  have t2 : ((a p : ℝ) ^ 2 - p) ^ 2 / p ^ 2 * e / (4 * π) ≤
      ((a p : ℝ) ^ 2 - p) ^ 2 * exp (-4 * π * (p : ℝ) ^ 2 * (2 / M)) / (4 * π * (p : ℝ) ^ 2) := by
    rw [div_mul_eq_mul_div, div_div, mul_comm ((p : ℝ) ^ 2) (4 * π)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h2 : e ≤ exp (-4 * π * (p : ℝ) ^ 2 * (2 / M)) := by push_cast at hE2; exact hE2
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have : 3 * e / (16 * π) ≤
      ((a p : ℝ) ^ 2 / p + ((a p : ℝ) ^ 2 - p) ^ 2 / p ^ 2) * e / (4 * π) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right hx he.le
    nlinarith
  linarith [show ((a p : ℝ) ^ 2 / p + ((a p : ℝ) ^ 2 - p) ^ 2 / p ^ 2) * e / (4 * π) =
      (a p : ℝ) ^ 2 / p * e / (4 * π) + ((a p : ℝ) ^ 2 - p) ^ 2 / p ^ 2 * e / (4 * π) by ring]

/-- **Hecke mass bound.** `(3e^(−8π)/(16π))·#{p ≤ √M prime, p ∤ M} ≤ 2‖f‖²`. -/
theorem goodPrimes_mul_le_petersson {W : WeierstrassCurve ℤ} {L : PeriodPair} {M : ℕ}
    {f : CuspForm (Gamma0 M) 2} (h : IsGloballyMinimalCastRingHom W L f) :
    ((goodPrimes (Nat.sqrt M) M).card : ℝ) * (3 * exp (-8 * π) / (16 * π)) ≤
      2 * modularGroupOut f := by
  obtain ⟨hΔ, hmin, -, hM, hq⟩ := h
  have hE := baseChangeLFunction W hΔ hmin
  set a := (W.baseChange ℚ).LFunction
  set S := goodPrimes (Nat.sqrt M) M
  set c := 3 * exp (-8 * π) / (16 * π)
  have hc0 : 0 ≤ c := by positivity
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hY : 1 < (M : ℝ) * (2 / M) := by rw [mul_div_cancel₀ _ hMpos.ne']; norm_num
  have hmass := coeffMass_le_two_petersson hM f a hq hE.1 hY
  set term : ℕ → ENNReal := fun n =>
    ENNReal.ofReal ((a n : ℝ) ^ 2 * exp (-4 * π * n * (2 / M)) / (4 * π * n))
  have hmem : ∀ p ∈ S, p.Prime ∧ p ^ 2 ≤ M ∧ ¬ (p : ℤ) ∣ W.Δ := by
    intro p hp
    obtain ⟨⟨hle, hpr⟩, hdvd⟩ := mem_goodPrimes.mp hp
    refine ⟨hpr, ?_, not_dvd_disc_of_not_dvd_level hE hq hpr hdvd⟩
    calc p ^ 2 ≤ (Nat.sqrt M) ^ 2 := Nat.pow_le_pow_left hle 2
      _ ≤ M := Nat.sqrt_le' M
  have hdisj : Disjoint S (S.image (· ^ 2)) := by
    rw [Finset.disjoint_left]
    intro p hp hp2
    obtain ⟨q, hq', rfl⟩ := Finset.mem_image.mp hp2
    have hqp := (hmem _ hq').1
    rw [pow_two] at hp
    exact Nat.not_prime_mul hqp.ne_one hqp.ne_one (hmem _ hp).1
  have hinj : Set.InjOn (fun p : ℕ => p ^ 2) S := fun x _ y _ hxy =>
    Nat.pow_left_injective two_ne_zero hxy
  -- ofReal(#S·c) ≤ Σ_{p∈S} (term p + term p²) ≤ Σ' term ≤ 2‖f‖²
  have hstep : ENNReal.ofReal ((S.card : ℝ) * c) ≤ ∑ p ∈ S, (term p + term (p ^ 2)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, ENNReal.ofReal_sum_of_nonneg (fun _ _ => hc0)]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hpr, hpM, hpΔ⟩ := hmem p hp
    have hpair := pair_mass_ge (M := M) hE hpr hpΔ hpM
    simp only [term]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hpair
  have hsplit : ∑ p ∈ S, (term p + term (p ^ 2)) = ∑ n ∈ S ∪ S.image (· ^ 2), term n := by
    rw [Finset.sum_union hdisj, Finset.sum_image hinj, Finset.sum_add_distrib]
  have htot := (hstep.trans (hsplit ▸ le_rfl)).trans
    ((ENNReal.sum_le_tsum (S ∪ S.image (· ^ 2))).trans hmass)
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)] at htot
  have hP0 := petersson_ge_const hM f a hq hE.1 hE.2.1
  rcases ENNReal.ofReal_le_ofReal_iff'.mp htot with h1 | h1
  · exact h1
  · have : 0 < exp (-4 * π) / (8 * π) := by positivity
    linarith

/-- **Unconditional Petersson bound at exponent `1/2 − ε`** (Hecke relations + Chebyshev). -/
theorem peterssonLowerBoundExp_half {ε : ℝ} (hε : 0 < ε) : PeterssonLowerBoundExp (1 / 2 - ε) := by
  set ε' := min ε (1 / 4)
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  obtain ⟨K, hK, hKM⟩ := rpow_le_goodPrimes hε'0 (min_le_right _ _)
  set c₀ := exp (-4 * π) / (8 * π)
  set c₁ := 3 * exp (-8 * π) / (16 * π) / 2
  have hc₀ : 0 < c₀ := by positivity
  have hc₁ : 0 < c₁ := by positivity
  refine ⟨min c₀ c₁ / K, by positivity, fun W L M f h => ?_⟩
  have h' := h
  obtain ⟨hΔ, hmin, -, hM, hq⟩ := h'
  have hE := baseChangeLFunction W hΔ hmin
  have hP0 : c₀ ≤ modularGroupOut f := petersson_ge_const hM f _ hq hE.1 hE.2.1
  have hP1 : ((goodPrimes (Nat.sqrt M) M).card : ℝ) * c₁ ≤ modularGroupOut f := by
    have := goodPrimes_mul_le_petersson h
    simp only [c₁]; linarith
  set m := max 1 ((goodPrimes (Nat.sqrt M) M).card : ℝ)
  have hm : min c₀ c₁ * m ≤ modularGroupOut f := by
    rcases le_total 1 ((goodPrimes (Nat.sqrt M) M).card : ℝ) with hle | hle
    · rw [show m = _ from max_eq_right hle]
      nlinarith [min_le_right c₀ c₁]
    · rw [show m = 1 from max_eq_left hle, mul_one]
      exact (min_le_left _ _).trans hP0
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hexp : (M : ℝ) ^ (1 / 2 - ε) ≤ (M : ℝ) ^ (1 / 2 - ε') :=
    rpow_le_rpow_of_exponent_le hMr (by linarith [min_le_left ε (1 / 4)])
  have hb := hexp.trans (hKM M hM)
  have hmin0 : 0 < min c₀ c₁ := lt_min hc₀ hc₁
  calc min c₀ c₁ / K * (M : ℝ) ^ (1 / 2 - ε) ≤ min c₀ c₁ / K * (K * m) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = min c₀ c₁ * m := by field_simp
    _ ≤ modularGroupOut f := hm

/-- **Szpiro at exponent `9 + 6δ + 6ε` from the compiled abc** (modularity a hypothesis, as in the
release): `max(|c₄|³, c₆²)^(1/6) ≤ K·M^(3/2+δ+ε)·(1 + log max(|c₄|³, c₆²))`. -/
theorem szpiro_of_abc_via_degree_hecke (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ K : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
      IsGloballyMinimalCastRingHom W L f →
        maxInProof_4 (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ) ≤
          K * (M : ℝ) ^ (3 / 2 + δ + ε) * (1 + log (maxInProof_4 (W.map (Int.castRingHom ℂ)))) := by
  obtain ⟨C, hC⟩ := modularDegree_le δ hδ
  obtain ⟨K, hK⟩ := szpiro_of_degree_exp (θ := 1 / 2 - ε) (C := C) hC (peterssonLowerBoundExp_half hε)
  refine ⟨K, fun W L M f h => ?_⟩
  have := hK W L M f h
  rwa [show (2 : ℝ) + δ - (1 / 2 - ε) = 3 / 2 + δ + ε by ring] at this

end AbsoluteShtuka.LFunctions
