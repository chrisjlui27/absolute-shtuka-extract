import Mathlib.Analysis.MeanInequalities

/-!
# The single-network certificate barrier

Setting (Dec 23 2026 thread "Characterise what any curved point must satisfy").
A planar spectral point (Alpöge `Flat`, OpenAI EG point) prices a GHZ network by
`2 ^ ⟪w, α⟫`, where `w(A)` is the mean width of the hull of the legs `A`. By Crofton's
formula `w = ∑_B c_B • [A crosses B]` with `c_B ≥ 0`, `∑ c_B = 1`, so on a single GHZ
network the point equals the weighted geometric mean `∏_B R_B ^ c_B` of the flattening
ranks `R_B`. Flattening ranks are monotone, multiplicative points.

This file proves, abstractly:

* `lower_barrier`: if `a ≤ T ^ n * b` (a restriction certificate) and the value `v` is
  at most the geometric mean on `a` and equal to it on `b`, then
  `v a ≤ gmean(T) ^ n * v b`. So certificates whose catalyst `b` is one network can never
  push a lower bound above `gmean(T) = ∏ R_B(T) ^ c_B`.
* `upper_barrier`: dually, certificates `T ^ n * b ≤ a` whose target `a` is one network
  can never push an upper bound below `gmean(T)`.
* `sum_gmean_le` (Hölder): on direct sums of networks the value is at most the geometric
  mean, so `lower_barrier` applies to any target `a` that is a direct sum of networks.
* `gmean_const`: for a tensor with every flattening rank `r` (e.g. the `W` state, `r = 2`),
  the barrier is exactly `r`, so one-network upper certificates are useless for `W`.

The abstract preorder `≤` stands for (asymptotic) restriction; points are monoid
homomorphisms to `ℝ` that are monotone and nonnegative.
-/

open Finset Real

namespace CertificateBarrier

variable {ι : Type*} (s : Finset ι) (c : ι → ℝ)

/-- Weighted geometric mean `∏ i ∈ s, x i ^ c i`. -/
noncomputable def gmean (x : ι → ℝ) : ℝ := ∏ i ∈ s, x i ^ c i

variable {s c}

lemma gmean_nonneg {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) : 0 ≤ gmean s c x :=
  prod_nonneg fun i hi => rpow_nonneg (hx i hi) _

lemma gmean_mul {x y : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i) :
    gmean s c (fun i => x i * y i) = gmean s c x * gmean s c y := by
  unfold gmean
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i hi => mul_rpow (hx i hi) (hy i hi)

lemma gmean_pow {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) (n : ℕ) :
    gmean s c (fun i => x i ^ n) = gmean s c x ^ n := by
  unfold gmean
  rw [← prod_pow]
  refine prod_congr rfl fun i hi => ?_
  show (x i ^ n) ^ c i = (x i ^ c i) ^ n
  rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul (hx i hi), ← rpow_mul (hx i hi), mul_comm]

lemma gmean_mono (hc : ∀ i ∈ s, 0 ≤ c i) {x y : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i)
    (hxy : ∀ i ∈ s, x i ≤ y i) : gmean s c x ≤ gmean s c y :=
  prod_le_prod₀ (fun i hi => rpow_nonneg (hx i hi) _) fun i hi =>
    rpow_le_rpow (hx i hi) (hxy i hi) (hc i hi)

/-- A tensor all of whose flattening ranks equal `r` has barrier exactly `r`. -/
lemma gmean_const (hsum : ∑ i ∈ s, c i = 1) {r : ℝ} (hr : 0 < r) :
    gmean s c (fun _ => r) = r := by
  unfold gmean
  rw [← rpow_sum_of_pos hr, hsum, rpow_one]

/-- **Hölder for geometric means.** With positive weights summing to one,
`∑_j ∏_i x_{j i} ^ c_i ≤ ∏_i (∑_j x_{j i}) ^ c_i`. Applied to flattening ranks, which are
additive on direct sums, this says a direct sum of networks is worth at most the
geometric mean of its flattening ranks. -/
theorem sum_gmean_le {κ : Type*} (t : Finset κ) (hc : ∀ i ∈ s, 0 < c i)
    (hsum : ∑ i ∈ s, c i = 1) (x : κ → ι → ℝ) (hx : ∀ j ∈ t, ∀ i ∈ s, 0 ≤ x j i) :
    ∑ j ∈ t, gmean s c (x j) ≤ gmean s c (fun i => ∑ j ∈ t, x j i) := by
  set S : ι → ℝ := fun i => ∑ j ∈ t, x j i with hS
  have hS0 : ∀ i ∈ s, 0 ≤ S i := fun i hi => sum_nonneg fun j hj => hx j hj i hi
  by_cases hpos : ∀ i ∈ s, 0 < S i
  · -- normalise each column by its sum and apply weighted AM–GM termwise
    have key : ∀ j ∈ t, gmean s c (x j) ≤
        gmean s c S * ∑ i ∈ s, c i * (x j i / S i) := by
      intro j hj
      have amgm := geom_mean_le_arith_mean_weighted s c (fun i => x j i / S i)
        (fun i hi => (hc i hi).le) hsum
        (fun i hi => div_nonneg (hx j hj i hi) (hpos i hi).le)
      have hsplit : gmean s c (x j) =
          gmean s c S * ∏ i ∈ s, (x j i / S i) ^ c i := by
        unfold gmean
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun i hi => ?_
        rw [div_rpow (hx j hj i hi) (hpos i hi).le, mul_div_cancel₀]
        exact (rpow_pos_of_pos (hpos i hi) _).ne'
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left amgm (gmean_nonneg hS0)
    calc ∑ j ∈ t, gmean s c (x j)
        ≤ ∑ j ∈ t, gmean s c S * ∑ i ∈ s, c i * (x j i / S i) := sum_le_sum key
      _ = gmean s c S * ∑ i ∈ s, c i * ((∑ j ∈ t, x j i) / S i) := by
          rw [← mul_sum, sum_comm]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          rw [← mul_sum, sum_div]
      _ = gmean s c S * ∑ i ∈ s, c i := by
          congr 1
          refine sum_congr rfl fun i hi => ?_
          rw [div_self (hpos i hi).ne', mul_one]
      _ = gmean s c S := by rw [hsum, mul_one]
  · -- some column sum vanishes: then every term of the left side vanishes
    push Not at hpos
    obtain ⟨i₀, hi₀, hle⟩ := hpos
    have hzero : S i₀ = 0 := le_antisymm hle (hS0 i₀ hi₀)
    have hcol : ∀ j ∈ t, x j i₀ = 0 := by
      intro j hj
      have := (sum_eq_zero_iff_of_nonneg fun j hj => hx j hj i₀ hi₀).1 hzero
      exact this j hj
    have hterm : ∀ j ∈ t, gmean s c (x j) = 0 := by
      intro j hj
      unfold gmean
      refine prod_eq_zero hi₀ ?_
      rw [hcol j hj, zero_rpow (hc i₀ hi₀).ne']
    rw [sum_eq_zero hterm]
    exact gmean_nonneg hS0

variable {R : Type*} [CommMonoid R] [Preorder R]

/-- Geometric mean of a family of points evaluated at `x`. -/
noncomputable def M (s : Finset ι) (c : ι → ℝ) (f : ι → R →* ℝ) (x : R) : ℝ :=
  gmean s c (fun i => f i x)

/-- **Lower barrier.** A restriction certificate `a ≤ T ^ n * b` whose catalyst `b` is valued
at the geometric mean, and whose target `a` is valued at most at it, proves at most
`v a ≤ M(T) ^ n * v b`. -/
theorem lower_barrier (f : ι → R →* ℝ) (hf0 : ∀ i x, 0 ≤ f i x)
    (hmono : ∀ i x y, x ≤ y → f i x ≤ f i y) (hc : ∀ i ∈ s, 0 ≤ c i) (v : R → ℝ)
    {a b T : R} {n : ℕ} (hcert : a ≤ T ^ n * b)
    (ha : v a ≤ M s c f a) (hb : v b = M s c f b) :
    v a ≤ M s c f T ^ n * v b := by
  have h1 : M s c f a ≤ M s c f (T ^ n * b) :=
    gmean_mono hc (fun i _ => hf0 i a) fun i _ => hmono i _ _ hcert
  have h2 : M s c f (T ^ n * b) = M s c f T ^ n * M s c f b := by
    unfold M
    simp only [map_mul, map_pow]
    rw [gmean_mul (fun i _ => pow_nonneg (hf0 i T) n) (fun i _ => hf0 i b),
      gmean_pow (fun i _ => hf0 i T)]
  rw [hb]
  exact ha.trans (h1.trans h2.le)

/-- **Upper barrier.** A certificate `T ^ n * b ≤ a` whose target `a` is valued at the geometric
mean and whose catalyst `b` at most at it proves at least `M(T) ^ n * v b ≤ v a`. -/
theorem upper_barrier (f : ι → R →* ℝ) (hf0 : ∀ i x, 0 ≤ f i x)
    (hmono : ∀ i x y, x ≤ y → f i x ≤ f i y) (hc : ∀ i ∈ s, 0 ≤ c i) (v : R → ℝ)
    {a b T : R} {n : ℕ} (hcert : T ^ n * b ≤ a)
    (ha : v a = M s c f a) (hb : v b ≤ M s c f b) :
    M s c f T ^ n * v b ≤ v a := by
  have h1 : M s c f (T ^ n * b) ≤ M s c f a :=
    gmean_mono hc (fun i _ => hf0 i _) fun i _ => hmono i _ _ hcert
  have h2 : M s c f (T ^ n * b) = M s c f T ^ n * M s c f b := by
    unfold M
    simp only [map_mul, map_pow]
    rw [gmean_mul (fun i _ => pow_nonneg (hf0 i T) n) (fun i _ => hf0 i b),
      gmean_pow (fun i _ => hf0 i T)]
  have hT : 0 ≤ M s c f T ^ n := pow_nonneg (gmean_nonneg fun i _ => hf0 i T) n
  rw [ha]
  calc M s c f T ^ n * v b ≤ M s c f T ^ n * M s c f b := mul_le_mul_of_nonneg_left hb hT
    _ = M s c f (T ^ n * b) := h2.symm
    _ ≤ M s c f a := h1

/-- **W-type corollary.** If every point in the family takes the value `r > 0` on `T`
(for the `W` state all flattening ranks are `2`), then a one-network upper certificate
`T ^ n * b ≤ a` proves no upper bound below `r`: `r ^ n * v b ≤ v a`. -/
theorem upper_barrier_const (f : ι → R →* ℝ) (hf0 : ∀ i x, 0 ≤ f i x)
    (hmono : ∀ i x y, x ≤ y → f i x ≤ f i y) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hsum : ∑ i ∈ s, c i = 1) (v : R → ℝ) {a b T : R} {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hT : ∀ i ∈ s, f i T = r) (hcert : T ^ n * b ≤ a)
    (ha : v a = M s c f a) (hb : v b ≤ M s c f b) :
    r ^ n * v b ≤ v a := by
  have hM : M s c f T = r := by
    have : M s c f T = gmean s c (fun _ => r) := by
      unfold M gmean
      exact prod_congr rfl fun i hi => by simp only [hT i hi]
    rw [this]
    exact gmean_const hsum hr
  have := upper_barrier f hf0 hmono hc v hcert ha hb
  rwa [hM] at this

end CertificateBarrier
