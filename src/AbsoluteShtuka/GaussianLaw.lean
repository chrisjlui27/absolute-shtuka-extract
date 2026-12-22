import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Is the Gaussian law needed? Pointwise against level-integrated threshold rounding

Memo: `research/gaussian-law-needed/gaussian-law-memo.md` in the project files.

In Sutherland's archive (project 11, our extract under `src/P`) the step
`ExplicitBounds.PrimeLevels.DepPrimesMatrixDepData.stepLevelLam` rounds a rational level `l / N`
to a real level `b` with `|l / N - b| ≤ δ` and pays

  `rankDistance (w.step (l / N)) (w.step b) ≤ 2 δ / λ`,

a *pointwise* bound in the level. It gets it from `hex.normal`, the field `normal` of
`PrimePowerModules.ValuationSubringMvPolynomial` (rank measure of `w` equal to
`gaussianReal 0 v`), whose density never exceeds `1 / √(2 π v)`. That field is proved by
`PrimePowerFiltrationSystem.exact` through `spanGeDigits`, which reads the rank measure off the
digit filtrations of the residue geometry, so the law traces back to the `chain` field of
`GaussianGeometry`.

Sernau's refactor (`lsernau/abc-lean` @ `6b1a33c`) carries no law: `GaussianModel` has
equivariance under local permutations *and rotations*, homogeneity, additivity and one norm,
and the only tail axiom is `AdelicModel.dist_truncate_sq_le`. What the rotations give is
`GaussianModel.inner_copy_filtration`: independent copies are orthogonal, a second-moment fact.

This file models a filtration of mass one by a finite law (atoms `x i`, weights `w i`; the
dimension of the step `{X ≥ b}` is the total weight of the atoms at or above `b`) and proves:

* `FiniteLaw.not_lipschitzRank_of_atom`: any atom rules out every pointwise bound
  `|rank b - rank b'| ≤ C |b - b'|`, whatever `C`.
* `rademacher_*`: the two-point law `±1` has every property that scale, the rotations' output
  (orthogonality of copies, the rotated variable with the same mean and variance) and thin tails
  deliver, and has no pointwise bound. So the stepLevelLam bound is not derivable from those
  properties alone.
* `rademacher_rotation_changes_law`: under true independence (convolution) the rotation by
  `π / 4` changes the Rademacher law. So a derivation of the Gaussian law from the rotations has
  to use that the sum of the copies is a convolution, i.e. a product rule for ranks on disjoint
  sites (our `prod`), and then it is Maxwell's characterisation. Sernau's model has neither.
* `FiniteLaw.integral_rank_sub_rank_add`: the *level-integrated* cost of moving a threshold by
  `δ` is exactly `δ`, for every law.
* `FiniteCoupling.integral_abs_rank_sub_le_sqrt`: the level-integrated rank gap of two coupled
  variables is at most their `L²` distance, for every law (Kolmogorov fails, `W₁ ≤ W₂` holds).

The last two are the law-free forms in which Sernau's edition states its comparisons
(`NearlyContains.relVal_le` integrates `relVal` over levels; heights are `-∫ deg y_a da`).
-/

open MeasureTheory Finset

namespace AbsoluteShtuka.GaussianLaw

/-- A finite law: atoms `x i` with nonnegative weights `w i` of total one. -/
structure FiniteLaw (ι : Type) [Fintype ι] where
  x : ι → ℝ
  w : ι → ℝ
  w_nonneg : ∀ i, 0 ≤ w i
  w_sum : ∑ i, w i = 1

namespace FiniteLaw

variable {ι : Type} [Fintype ι] (L : FiniteLaw ι)

/-- The dimension of the step `{X ≥ b}`: the weight of the atoms at or above `b`. -/
noncomputable def rank (b : ℝ) : ℝ := ∑ i, if b ≤ L.x i then L.w i else 0

/-- The mean. -/
def mean : ℝ := ∑ i, L.w i * L.x i

/-- The second moment (the squared norm of a centred filtration). -/
def var : ℝ := ∑ i, L.w i * L.x i ^ 2

/-- The pointwise bound that `stepLevelLam` uses, with constant `C` (there `C = 1 / √(2 π v)`). -/
def LipschitzRank (C : ℝ) : Prop := ∀ b b' : ℝ, |L.rank b - L.rank b'| ≤ C * |b - b'|

/-- Moving the threshold up by `δ ≥ 0` loses at least the weight of an atom at the old threshold. -/
theorem weight_le_rank_sub_rank (i : ι) {δ : ℝ} (hδ : 0 < δ) :
    L.w i ≤ L.rank (L.x i) - L.rank (L.x i + δ) := by
  unfold rank
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤
      ((if L.x i ≤ L.x j then L.w j else 0) - if L.x i + δ ≤ L.x j then L.w j else 0) := by
    intro j _
    by_cases h2 : L.x i + δ ≤ L.x j
    · have h1 : L.x i ≤ L.x j := by linarith
      simp [h1, h2]
    · by_cases h1 : L.x i ≤ L.x j
      · simp [h1, h2, L.w_nonneg j]
      · simp [h1, h2]
  have := Finset.single_le_sum hterm (Finset.mem_univ i)
  have hn : ¬ (L.x i + δ ≤ L.x i) := by linarith
  simpa [hn] using this

/-- **An atom rules out every pointwise bound.** If some atom has positive weight, no constant
`C` gives `|rank b - rank b'| ≤ C |b - b'|`. -/
theorem not_lipschitzRank_of_atom (i : ι) (hi : 0 < L.w i) (C : ℝ) : ¬ L.LipschitzRank C := by
  intro h
  set δ : ℝ := L.w i / (2 * (|C| + 1)) with hδdef
  have hC : 0 < |C| + 1 := by positivity
  have hδ : 0 < δ := by positivity
  have key := L.weight_le_rank_sub_rank i hδ
  have hb := h (L.x i) (L.x i + δ)
  have habs : |L.x i - (L.x i + δ)| = δ := by
    rw [show L.x i - (L.x i + δ) = -δ by ring, abs_neg, abs_of_pos hδ]
  rw [habs] at hb
  have h1 : L.rank (L.x i) - L.rank (L.x i + δ) ≤ C * δ := (le_abs_self _).trans hb
  have h2 : C * δ ≤ |C| * δ := mul_le_mul_of_nonneg_right (le_abs_self C) hδ.le
  have h3 : (|C| + 1) * δ = L.w i / 2 := by
    rw [hδdef]; field_simp
  nlinarith

/-- The pointwise identity behind threshold rounding: moving the threshold from `b` to `b + δ`
removes exactly the atoms in `(b, b + δ]` shifted, i.e. those `x i` with `b ∈ (x i - δ, x i]`. -/
theorem rank_sub_rank_add {δ : ℝ} (hδ : 0 ≤ δ) (b : ℝ) :
    L.rank b - L.rank (b + δ) =
      ∑ i, (Set.Ioc (L.x i - δ) (L.x i)).indicator (fun _ => L.w i) b := by
  unfold rank
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h2 : b + δ ≤ L.x i
  · have h1 : b ≤ L.x i := by linarith
    have hn : b ∉ Set.Ioc (L.x i - δ) (L.x i) := fun hb => by linarith [hb.1]
    simp [h1, h2, hn]
  · by_cases h1 : b ≤ L.x i
    · have hm : b ∈ Set.Ioc (L.x i - δ) (L.x i) := ⟨by linarith, h1⟩
      simp [h1, h2, hm]
    · have hn : b ∉ Set.Ioc (L.x i - δ) (L.x i) := fun hb => h1 hb.2
      simp [h1, h2, hn]

/-- **Level-integrated threshold rounding is law-free.** For every finite law and `δ ≥ 0`,
`∫ (rank b - rank (b + δ)) db = δ`: the cost of rounding a threshold by `δ`, averaged over
levels, is `δ`, atoms or not. -/
theorem integral_rank_sub_rank_add {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ b, (L.rank b - L.rank (b + δ)) = δ := by
  simp_rw [L.rank_sub_rank_add hδ]
  rw [integral_finsetSum]
  · simp_rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc, smul_eq_mul]
    simp only [sub_sub_cancel, max_eq_left hδ]
    rw [← Finset.mul_sum, L.w_sum, mul_one]
  · intro i _
    exact (integrableOn_const (by simp [Real.volume_Ioc])).integrable_indicator measurableSet_Ioc

end FiniteLaw

/-- Two random variables on one finite sample space: a coupling. -/
structure FiniteCoupling (ι : Type) [Fintype ι] where
  x : ι → ℝ
  y : ι → ℝ
  w : ι → ℝ
  w_nonneg : ∀ i, 0 ≤ w i
  w_sum : ∑ i, w i = 1

namespace FiniteCoupling

variable {ι : Type} [Fintype ι] (P : FiniteCoupling ι)

/-- The law of the first variable. -/
def lawX : FiniteLaw ι := ⟨P.x, P.w, P.w_nonneg, P.w_sum⟩

/-- The law of the second variable. -/
def lawY : FiniteLaw ι := ⟨P.y, P.w, P.w_nonneg, P.w_sum⟩

private theorem abs_ite_sub_ite_le (i : ι) (b : ℝ) :
    |(if b ≤ P.x i then P.w i else 0) - (if b ≤ P.y i then P.w i else 0)| ≤
      (Set.Ioc (min (P.x i) (P.y i)) (max (P.x i) (P.y i))).indicator (fun _ => P.w i) b := by
  have hw := P.w_nonneg i
  by_cases hx : b ≤ P.x i <;> by_cases hy : b ≤ P.y i
  · simp only [hx, hy, ↓reduceIte, sub_self, abs_zero]
    exact Set.indicator_nonneg (fun _ _ => hw) b
  · have hm : b ∈ Set.Ioc (min (P.x i) (P.y i)) (max (P.x i) (P.y i)) :=
      ⟨lt_of_le_of_lt (min_le_right _ _) (lt_of_not_ge hy), hx.trans (le_max_left _ _)⟩
    simp [hx, hy, hm, abs_of_nonneg hw]
  · have hm : b ∈ Set.Ioc (min (P.x i) (P.y i)) (max (P.x i) (P.y i)) :=
      ⟨lt_of_le_of_lt (min_le_left _ _) (lt_of_not_ge hx), hy.trans (le_max_right _ _)⟩
    simp [hx, hy, hm, abs_of_nonneg hw]
  · simp only [hx, hy, ↓reduceIte, sub_self, abs_zero]
    exact Set.indicator_nonneg (fun _ _ => hw) b

private theorem integrable_indicator (i : ι) :
    Integrable ((Set.Ioc (min (P.x i) (P.y i)) (max (P.x i) (P.y i))).indicator
      (fun _ => P.w i)) :=
  (integrableOn_const (by simp [Real.volume_Ioc])).integrable_indicator measurableSet_Ioc

/-- **Level-integrated rank gap ≤ mean distance.** `∫ |rank_X b - rank_Y b| db ≤ 𝔼 |X - Y|`. -/
theorem integral_abs_rank_sub_le :
    ∫ b, |P.lawX.rank b - P.lawY.rank b| ≤ ∑ i, P.w i * |P.x i - P.y i| := by
  have hpt : ∀ b, |P.lawX.rank b - P.lawY.rank b| ≤
      ∑ i, (Set.Ioc (min (P.x i) (P.y i)) (max (P.x i) (P.y i))).indicator (fun _ => P.w i) b := by
    intro b
    simp only [FiniteLaw.rank, lawX, lawY]
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => P.abs_ite_sub_ite_le i b)
  have hint : Integrable (fun b => ∑ i,
      (Set.Ioc (min (P.x i) (P.y i)) (max (P.x i) (P.y i))).indicator (fun _ => P.w i) b) :=
    integrable_finsetSum _ fun i _ => P.integrable_indicator i
  calc ∫ b, |P.lawX.rank b - P.lawY.rank b|
      ≤ ∫ b, ∑ i, (Set.Ioc (min (P.x i) (P.y i)) (max (P.x i) (P.y i))).indicator
          (fun _ => P.w i) b :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun b => abs_nonneg _) hint
          (Filter.Eventually.of_forall hpt)
    _ = ∑ i, P.w i * |P.x i - P.y i| := by
        rw [integral_finsetSum _ fun i _ => P.integrable_indicator i]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc, smul_eq_mul,
          max_eq_left (sub_nonneg.2 (min_le_max)), max_sub_min_eq_abs, mul_comm, abs_sub_comm]

/-- `𝔼 |X - Y| ≤ ‖X - Y‖₂` for weights of total one (Cauchy–Schwarz). -/
theorem sum_abs_le_sqrt :
    ∑ i, P.w i * |P.x i - P.y i| ≤ Real.sqrt (∑ i, P.w i * (P.x i - P.y i) ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (P.w i))
    (fun i => Real.sqrt (P.w i) * |P.x i - P.y i|)
  have h1 : ∀ i, Real.sqrt (P.w i) * (Real.sqrt (P.w i) * |P.x i - P.y i|) =
      P.w i * |P.x i - P.y i| := fun i => by
    rw [← mul_assoc, Real.mul_self_sqrt (P.w_nonneg i)]
  have h2 : ∀ i, Real.sqrt (P.w i) ^ 2 = P.w i := fun i => Real.sq_sqrt (P.w_nonneg i)
  have h3 : ∀ i, (Real.sqrt (P.w i) * |P.x i - P.y i|) ^ 2 = P.w i * (P.x i - P.y i) ^ 2 :=
    fun i => by rw [mul_pow, h2, sq_abs]
  simp only [h1, h2, h3, P.w_sum, one_mul] at cs
  exact cs

/-- **Distance controls rank in the integrated sense, for every law.** The level-integrated rank
gap of two coupled variables is at most their `L²` distance. (The pointwise, Kolmogorov, version
needs a density bound; this one does not.) -/
theorem integral_abs_rank_sub_le_sqrt :
    ∫ b, |P.lawX.rank b - P.lawY.rank b| ≤ Real.sqrt (∑ i, P.w i * (P.x i - P.y i) ^ 2) :=
  P.integral_abs_rank_sub_le.trans P.sum_abs_le_sqrt

end FiniteCoupling

/-! ### The Rademacher law: every second-order consequence, no pointwise bound -/

/-- The fair sign `X = ±1`. -/
noncomputable def rademacher : FiniteLaw Bool where
  x b := if b then 1 else -1
  w _ := 1 / 2
  w_nonneg _ := by norm_num
  w_sum := by simp

theorem rademacher_mean : rademacher.mean = 0 := by
  simp [FiniteLaw.mean, rademacher]

theorem rademacher_var : rademacher.var = 1 := by
  simp [FiniteLaw.var, rademacher]

/-- Thin tails in the strongest form: no mass outside `[-1, 1]`. -/
theorem rademacher_bounded (i : Bool) : |rademacher.x i| ≤ 1 := by
  cases i <;> simp [rademacher]

/-- Two independent copies `X`, `X'` on `Bool × Bool` with weights `1 / 4`. -/
noncomputable def copyX (i : Bool × Bool) : ℝ := rademacher.x i.1
noncomputable def copyX' (i : Bool × Bool) : ℝ := rademacher.x i.2

/-- **Orthogonality of independent copies**, the fact the rotations give in Sernau's model
(`GaussianModel.inner_copy_filtration`). -/
theorem rademacher_copies_orthogonal : ∑ i : Bool × Bool, (1 / 4 : ℝ) * (copyX i * copyX' i) = 0 := by
  simp [Fintype.sum_prod_type, copyX, copyX', rademacher]

/-- **The rotated variable `a X + b X'` (`a² + b² = 1`) has the mean and the variance of `X`.** -/
theorem rademacher_rotation_moments (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    ∑ i : Bool × Bool, (1 / 4 : ℝ) * (a * copyX i + b * copyX' i) = 0 ∧
      ∑ i : Bool × Bool, (1 / 4 : ℝ) * (a * copyX i + b * copyX' i) ^ 2 = 1 := by
  constructor
  · simp [Fintype.sum_prod_type, copyX, copyX', rademacher]; ring
  · simp [Fintype.sum_prod_type, copyX, copyX', rademacher]; nlinarith [hab]

/-- **No pointwise bound.** No constant `C` gives the Rademacher law the bound of `stepLevelLam`. -/
theorem rademacher_not_lipschitzRank (C : ℝ) : ¬ rademacher.LipschitzRank C :=
  rademacher.not_lipschitzRank_of_atom true (by norm_num [rademacher]) C

/-- Under true independence the rotation by `π / 4` changes the Rademacher law: the step
`{(X + X') / √2 ≥ 0}` has dimension `3 / 4`, against `1 / 2` for `{X ≥ 0}`. So the Rademacher law
is ruled out once the sum of independent copies is a convolution (Maxwell's argument); the
rotations alone, which give only `rademacher_copies_orthogonal`, do not rule it out. -/
theorem rademacher_rotation_changes_law :
    (∑ i : Bool × Bool, if (0 : ℝ) ≤ (copyX i + copyX' i) / Real.sqrt 2 then (1 / 4 : ℝ) else 0)
      = 3 / 4 ∧ rademacher.rank 0 = 1 / 2 := by
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  constructor
  · simp [Fintype.sum_prod_type, copyX, copyX', rademacher, div_nonneg_iff, hs.le, not_le.2 hs]
    norm_num
  · simp [FiniteLaw.rank, rademacher]

end AbsoluteShtuka.GaussianLaw
