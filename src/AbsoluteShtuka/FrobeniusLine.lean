import P.Framework.PointHyperplaneModels.SpectralRepresentations.InftyOnePoint
import P.Framework.PointHyperplaneModels.SpectralRepresentations.TsubEqZeroOfLeCoeSubDef
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition
import P.Framework.PointHyperplaneModels.SpectralRepresentations.StarEqLogb
import P.Framework.PointHyperplaneModels.SpectralRepresentations.OnePointInfty

/-!
# The Frobenius limit on P¹ and the star-extremal grid (tracks 37, 39, 40)

What the research tracks found about `frobeniusLimit` / `frobeniusLimitFp` and `IsStarExtremal`:

* Track 37: `frobeniusLimit` is Langer's strong Harder–Narasimhan limit of a parabolic bundle on P¹, read in
  one fibre. For integer-step data it is already reached at `f = 0`: it equals `onePointData`
  (`rangeConditionDataEq`).
* Track 39: `S ≤ (p − 1)·r` (`setoidBound`). Equality (`IsStarExtremal`) holds iff the weight `γ` lies on the grid
  `μ·p^ℤ` a.e. The closed form is `S² = ∫ 2((p+1)γ/2 − ⌈γ⌉_μ)² dm` (`powIdentity_49`), where
  `⌈γ⌉_μ = logbPrime_2 p γ μ` is the smallest `μ·p^n` that is `≥ γ`.
* Track 40: a depth-1 hand formula `3·min(P, t) − P ≤ 2t`, with equality iff `P = t`.

## Lean-proved here

* `gap_identity`, `grid_gap_le`, `grid_gap_eq_iff`, `grid_gap_lt_of_not_mem_grid`: the pointwise form of track 39.
  For `t ≥ 0` and `μ > 0` the integrand of `measureLogbPrime` is at most `(p−1)²t²/2`. For `t > 0`
  equality holds iff `t = μ·p^n` for some `n : ℤ`.
* `logbPrime_2_three_two`, `gap_three_two`, `bound_three_two`, `not_mem_grid_three_two`: the gap-2 instance
  `p = 3`, `μ = 1`, `t = 2`. Here `⌈2⌉₁ = 3`, the integrand is `2` and the bound is `8`.
* `frobeniusLimitFp_eq_onePointData`: track 37's `f = 0` statement for `frobeniusLimitFp`, for integer-step data.
* `depthOne_le`, `depthOne_eq_iff`: track 40's depth-1 formula as plain real arithmetic.

* `ae_grid_of_isStarExtremal`, `isStarExtremal_of_ae_grid`, `isStarExtremal_iff_ae_grid`: the integrated form of
  track 39 and the converse of `limIcc`. `(B.ofWeight γ).IsStarExtremal` holds iff `B.m`-a.e. `γ μ = 0` or
  `γ μ = μ·p^n` for some `n : ℤ`. The proof squares `IsStarExtremal`, compares `S² = ∫ (p−1)²γ²/2` with
  `powIdentity_49`, and applies `integral_eq_zero_iff_of_nonneg_ae` to the nonnegative gap from `grid_gap_le`.

## Computed only in Python, not proved here

* The Langer / Harder–Narasimhan reading of `frobeniusLimit`, and track 40's numerical depth checks.
-/

noncomputable section
namespace AbsoluteShtuka.FrobeniusLine
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

/-! ### Pointwise grid inequality (track 39) -/

/-- The algebra behind the grid bound: the gap between `(P−1)²t²/2` and `2((P+1)t/2 − c)²` is
`2(c − t)(Pt − c)`. It is nonnegative exactly for `t ≤ c ≤ Pt`. -/
theorem gap_identity (P t c : ℝ) :
    (P - 1) ^ 2 * t ^ 2 / 2 - 2 * ((P + 1) * t / 2 - c) ^ 2 = 2 * ((c - t) * (P * t - c)) := by
  ring

/-- The pointwise grid inequality: the integrand of `BoundedWeight.measureLogbPrime` at a value `t ≥ 0` is at most
`(p−1)²t²/2`. -/
theorem grid_gap_le {p : ℕ} [Fact p.Prime] {t μ : ℝ} (ht : 0 ≤ t) (hμ : 0 < μ) :
    2 * (((p : ℝ) + 1) * t / 2 - BoundedWeight.logbPrime_2 p t μ) ^ 2 ≤ ((p : ℝ) - 1) ^ 2 * t ^ 2 / 2 := by
  obtain ⟨h₁, h₂⟩ := BoundedWeight.tLeLogbPrime_2 (p := p) ht hμ
  have hprod : 0 ≤ (BoundedWeight.logbPrime_2 p t μ - t) * ((p : ℝ) * t - BoundedWeight.logbPrime_2 p t μ) :=
    mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 h₂)
  have key := gap_identity (p : ℝ) t (BoundedWeight.logbPrime_2 p t μ)
  linarith

/-- `logbPrime_2 p t μ` for `t ≠ 0` is a grid point `μ * p ^ n`. -/
theorem logbPrime_2_mem_grid {p : ℕ} {t μ : ℝ} (ht : t ≠ 0) :
    ∃ n : ℤ, BoundedWeight.logbPrime_2 p t μ = μ * (p : ℝ) ^ n :=
  ⟨⌈Real.logb p (t / μ)⌉, by
    exact ite_eq_right_of_eq_false _ _ (eq_false ht)⟩

/-- Equality in the pointwise grid inequality: for `t > 0` it holds iff `t` lies on the grid `μ * p ^ ℤ`. -/
theorem grid_gap_eq_iff {p : ℕ} [Fact p.Prime] {t μ : ℝ} (ht : 0 < t) (hμ : 0 < μ) :
    2 * (((p : ℝ) + 1) * t / 2 - BoundedWeight.logbPrime_2 p t μ) ^ 2 = ((p : ℝ) - 1) ^ 2 * t ^ 2 / 2 ↔
      ∃ n : ℤ, t = μ * (p : ℝ) ^ n := by
  have key := gap_identity (p : ℝ) t (BoundedWeight.logbPrime_2 p t μ)
  obtain ⟨_, h₂⟩ := BoundedWeight.tLeMul (p := p) ht hμ
  constructor
  · intro h
    have h0 : (BoundedWeight.logbPrime_2 p t μ - t) * ((p : ℝ) * t - BoundedWeight.logbPrime_2 p t μ) = 0 := by
      linarith
    have hne : (p : ℝ) * t - BoundedWeight.logbPrime_2 p t μ ≠ 0 := (sub_pos.2 h₂).ne'
    have hc : BoundedWeight.logbPrime_2 p t μ - t = 0 := (mul_eq_zero.1 h0).resolve_right hne
    obtain ⟨n, hn⟩ := logbPrime_2_mem_grid (p := p) (μ := μ) ht.ne'
    exact ⟨n, by linarith⟩
  · rintro ⟨n, hn⟩
    have hlt : μ * (p : ℝ) ^ n < (p : ℝ) * t := by
      rw [← hn]
      exact lt_mul_of_one_lt_left ht (BoundedWeight.pStrictBound (p := p))
    have hc : BoundedWeight.logbPrime_2 p t μ = μ * (p : ℝ) ^ n :=
      BoundedWeight.logbPrimeEqPow (p := p) ht hμ ⟨hn.le, hlt⟩
    have hc' : BoundedWeight.logbPrime_2 p t μ = t := hc.trans hn.symm
    rw [hc']
    ring

/-- Off the grid the pointwise inequality is strict. -/
theorem grid_gap_lt_of_not_mem_grid {p : ℕ} [Fact p.Prime] {t μ : ℝ} (ht : 0 < t) (hμ : 0 < μ)
    (h : ¬ ∃ n : ℤ, t = μ * (p : ℝ) ^ n) :
    2 * (((p : ℝ) + 1) * t / 2 - BoundedWeight.logbPrime_2 p t μ) ^ 2 < ((p : ℝ) - 1) ^ 2 * t ^ 2 / 2 :=
  lt_of_le_of_ne (grid_gap_le ht.le hμ) fun e => h ((grid_gap_eq_iff ht hμ).1 e)

/-! ### The gap-2 instance `p = 3`, `μ = 1`, `t = 2` -/

/-- The smallest `3 ^ n` that is `≥ 2` is `3`. -/
theorem logbPrime_2_three_two : BoundedWeight.logbPrime_2 3 2 1 = 3 := by
  have h : BoundedWeight.logbPrime_2 3 2 1 = 1 * ((3 : ℕ) : ℝ) ^ (1 : ℤ) :=
    BoundedWeight.logbPrimeEqPow (p := 3) (t := 2) (μ := 1) (n := 1) (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩
  rw [h]
  norm_num

/-- The integrand value at `p = 3`, `μ = 1`, `t = 2`: `2 (4 − 3)² = 2`. -/
theorem gap_three_two :
    2 * ((((3 : ℕ) : ℝ) + 1) * 2 / 2 - BoundedWeight.logbPrime_2 3 2 1) ^ 2 = 2 := by
  rw [logbPrime_2_three_two]
  norm_num

/-- The bound at `p = 3`, `t = 2`: `(3 − 1)² · 2² / 2 = 8`. -/
theorem bound_three_two : (((3 : ℕ) : ℝ) - 1) ^ 2 * (2 : ℝ) ^ 2 / 2 = 8 := by
  norm_num

/-- `2` is not on the grid `3 ^ ℤ`, read off from `2 ≠ 8` and `grid_gap_eq_iff`. -/
theorem not_mem_grid_three_two : ¬ ∃ n : ℤ, (2 : ℝ) = 1 * ((3 : ℕ) : ℝ) ^ n := by
  intro h
  have e := (grid_gap_eq_iff (p := 3) (t := 2) (μ := 1) (by norm_num) (by norm_num)).2 h
  rw [gap_three_two, bound_three_two] at e
  norm_num at e

/-! ### The Frobenius limit at `f = 0` for integer-step data (track 37) -/

section FrobeniusLimitFp
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteMassSubmoduleSystem.{0} K}

/-- For integer-step data supported in `[-R, R]`, the Frobenius-twisted limit on `P¹(F_p)` needs no limit. It is
the fibre of the saturated filtration of the untwisted data (`onePointData`), which is the `f = 0` term.
This is `rangeConditionDataEq` specialised to the nodes `P¹(F_p) ⊆ P¹(K)`. -/
theorem frobeniusLimitFp_eq_onePointData {R : ℕ} (z : OnePoint (ZMod p) → M.F)
    (hz : ∀ s, ArithmeticProofFramework.BinaryForms.IsIntegerStepWithin (z s) R) (t : OnePoint K) :
    frobeniusLimitFp z t =
      onePointData (Finset.univ.map (onePointEmbedding p)) (fun v => z (Function.invFun (onePointEmbedding p) v)) R t := by
  try unfold ArithmeticProofFramework.ResidueGeometry.frobeniusLimitFp
  refine ArithmeticProofFramework.ResidueGeometry.rangeConditionDataEq p (Finset.univ.map (onePointEmbedding p))
    (fun v => z (Function.invFun (onePointEmbedding p) v)) t fun v hv => ?_
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hv
  simpa only [ArithmeticProofFramework.ResidueGeometry.invFunEqU] using hz s

end FrobeniusLimitFp

/-! ### Track 40's depth-1 hand formula (plain-math model) -/

/-- Track 40's depth-1 hand formula as a **plain-math model**: `3·min(P, t) − P ≤ 2t`. This is real arithmetic only.
It is not tied to `SubfieldSubringFlatModulesData.zMod_43` or any other object of the release. -/
theorem depthOne_le (P t : ℝ) (_hP : 0 < P) : 3 * min P t - P ≤ 2 * t := by
  rcases le_total P t with h | h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    linarith

/-- Equality in the depth-1 formula holds iff `P = t` (plain-math model; not tied to `zMod_43`). -/
theorem depthOne_eq_iff (P t : ℝ) (_hP : 0 < P) (_ht : 0 < t) : 3 * min P t - P = 2 * t ↔ P = t := by
  constructor
  · intro e
    rcases le_total P t with h | h
    · rw [min_eq_left h] at e
      linarith
    · rw [min_eq_right h] at e
      linarith
  · rintro rfl
    rw [min_self]
    ring

/-! ### The converse of `limIcc` (track 39, integrated) -/

section StarExtremalGrid
open MeasureTheory PointHyperplaneModel RadialMetricAction IsCompleteCAT0
open scoped NNReal
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
variable {X : PointHyperplaneModel a}

/-- The converse of `SpectralRepresentation.limIcc`: a star-extremal weight lies on the grid `μ·p^ℤ` (or vanishes)
`B.m`-almost everywhere. -/
theorem ae_grid_of_isStarExtremal (hM : M.mass = 1) (B : SpectralRepresentation X) (γ : BoundedWeight (p := p))
    (h : (B.ofWeight γ).IsStarExtremal) :
    ∀ᵐ μ ∂B.m, γ.1 μ = 0 ∨ ∃ n : ℤ, (γ.1 μ : ℝ) = μ * (p : ℝ) ^ n := by
  set g := γ.primeLogbPrime
  have hγγ := B.integrableGtGaussianReal γ γ
  have hγg := B.integrableGtGaussianReal γ g
  have hgg := B.integrableGtGaussianReal g g
  set H : ℝ → ℝ := fun μ => ((p : ℝ) - 1) ^ 2 * (γ.1 μ : ℝ) ^ 2 / 2
  set G : ℝ → ℝ := fun μ => 2 * (((p : ℝ) + 1) * (γ.1 μ : ℝ) / 2 - (g.1 μ : ℝ)) ^ 2
  have hH : Integrable H B.m :=
    (hγγ.const_mul (((p : ℝ) - 1) ^ 2 / 2)).congr (.of_forall fun μ => by simp only [H]; ring)
  have hG : Integrable G B.m :=
    (((hγγ.const_mul ((((p : ℝ) + 1) ^ 2) / 2)).sub (hγg.const_mul (2 * ((p : ℝ) + 1)))).add (hgg.const_mul 2)).congr
      (.of_forall fun μ => by simp only [G, Pi.add_apply, Pi.sub_apply]; ring)
  -- `∫ H = S²` and `∫ G = S²`
  have hS : (B.ofWeight γ).S = ((p : ℝ) - 1) * radius ((B.ofWeight γ).pointFiltration OnePoint.infty) := h
  have intH : ∫ μ, H μ ∂B.m = (B.ofWeight γ).S ^ 2 := by
    rw [hS, mul_pow, CosSinDistCondition.setoidEqPow, B.pairing_ofWeight_eq_integral, ← integral_div,
      ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun μ => by simp only [H]; ring)
  have intG : ∫ μ, G μ ∂B.m = (B.ofWeight γ).S ^ 2 := by
    rw [B.powIdentity_49 hM, BoundedWeight.measureLogbPrime]
    exact B.integralIdentity_9 fun μ hμ => by simp only [G, g, γ.logbPrimeIdentity_3 hμ]
  have hzero : ∫ μ, (H - G) μ ∂B.m = 0 := by
    show ∫ μ, (H μ - G μ) ∂B.m = 0
    rw [integral_sub hH hG, intH, intG, sub_self]
  have hnonneg : 0 ≤ᵐ[B.m] (H - G) := B.aevalMemAdjoin_2.mono fun μ hμ => by
    have hμ0 : (0 : ℝ) < μ := one_pos.trans_le hμ.1
    have := grid_gap_le (p := p) (γ.1 μ).2 hμ0
    simp only [Pi.zero_apply, Pi.sub_apply, H, G, g, γ.logbPrimeIdentity_3 hμ]
    exact sub_nonneg.2 this
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg (hH.sub hG)).1 hzero
  filter_upwards [hae, B.aevalMemAdjoin_2] with μ hμ hIco
  have hμ0 : (0 : ℝ) < μ := one_pos.trans_le hIco.1
  rcases eq_or_ne (γ.1 μ) 0 with h0 | h0
  · exact .inl h0
  · refine .inr ((grid_gap_eq_iff (p := p) (lt_of_le_of_ne (γ.1 μ).2 (Ne.symm (NNReal.coe_ne_zero.2 h0))) hμ0).1 ?_)
    simp only [Pi.zero_apply, Pi.sub_apply, H, G, g, γ.logbPrimeIdentity_3 hIco] at hμ
    exact (sub_eq_zero.1 hμ).symm

/-- `limIcc` with an almost-everywhere hypothesis. -/
theorem isStarExtremal_of_ae_grid (hM : M.mass = 1) (B : SpectralRepresentation X) (γ : BoundedWeight (p := p))
    (h : ∀ᵐ μ ∂B.m, γ.1 μ = 0 ∨ ∃ n : ℤ, (γ.1 μ : ℝ) = μ * (p : ℝ) ^ n) :
    (B.ofWeight γ).IsStarExtremal := by
  set A : Set ℝ := {μ | γ.1 μ = 0} ∪ ⋃ n : ℤ, γ.idealInclusion n
  have hA : MeasurableSet A :=
    (γ.2.1 (measurableSet_singleton 0)).union (MeasurableSet.iUnion fun n => γ.measurableSetIdealInclusion n)
  have hmem : ∀ μ, μ ∈ A ↔ (γ.1 μ = 0 ∨ ∃ n : ℤ, (γ.1 μ : ℝ) = μ * (p : ℝ) ^ n) := fun μ => by
    simp [A, BoundedWeight.idealInclusion]
  have h' := B.limIcc hM (γ.on hA) fun μ _ => by
    by_cases hμ : μ ∈ A
    · change A.indicator (γ.1 : ℝ → ℝ≥0) μ = 0 ∨ ∃ n : ℤ, ((A.indicator (γ.1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) = μ * (p : ℝ) ^ n
      rw [Set.indicator_of_mem hμ]
      exact (hmem μ).1 hμ
    · left
      exact Set.indicator_of_notMem hμ _
  refine h'.congr hM (B.eqvInProof_24 (h.mono fun μ hμ => ?_))
  change A.indicator (γ.1 : ℝ → ℝ≥0) μ = γ.1 μ
  exact Set.indicator_of_mem ((hmem μ).2 hμ) _

/-- The converse of `limIcc`, as an iff: `B.ofWeight γ` is star-extremal iff `γ` vanishes or lies on the grid
`μ·p^ℤ`, `B.m`-almost everywhere. -/
theorem isStarExtremal_iff_ae_grid (hM : M.mass = 1) (B : SpectralRepresentation X) (γ : BoundedWeight (p := p)) :
    (B.ofWeight γ).IsStarExtremal ↔ ∀ᵐ μ ∂B.m, γ.1 μ = 0 ∨ ∃ n : ℤ, (γ.1 μ : ℝ) = μ * (p : ℝ) ^ n :=
  ⟨ae_grid_of_isStarExtremal hM B γ, isStarExtremal_of_ae_grid hM B γ⟩

end StarExtremalGrid

end AbsoluteShtuka.FrobeniusLine
