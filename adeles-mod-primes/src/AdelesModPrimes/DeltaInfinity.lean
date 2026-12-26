import Mathlib

/-!
# DeltaInfinity (round 4): the archimedean "p-derivation" δ_∞ x = x log|x|

* `dInf_mul`        : exact Leibniz rule on all of ℝ.
* `dInf_add_defect` : additive defect = entropy carry a log(c/a) + b log(c/b) ≥ 0.
* `wInf_eq`         : W_∞(a,b) = a δ_∞ b − b δ_∞ a = a b (log|b| − log|a|).
* `leibniz_unique`  : any f continuous on (0,∞) with Leibniz there is λ·x log x.
* `buium_limit`     : (x − x^p)/(p − 1) → −x log x as p → 1  (Buium δ_p, rescaled, at "p = 1").
-/

namespace AdelesModPrimes.DeltaInfinity
open Real Filter Topology

noncomputable def dInf (x : ℝ) : ℝ := x * Real.log |x|

noncomputable def wInf (a b : ℝ) : ℝ := a * dInf b - b * dInf a

theorem dInf_mul (x y : ℝ) : dInf (x * y) = x * dInf y + y * dInf x := by
  unfold dInf
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  rw [abs_mul, Real.log_mul (abs_ne_zero.mpr hx) (abs_ne_zero.mpr hy)]
  ring

theorem dInf_add_defect {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    dInf (a + b) - dInf a - dInf b
      = a * Real.log ((a + b) / a) + b * Real.log ((a + b) / b) := by
  unfold dInf
  rw [abs_of_pos ha, abs_of_pos hb, abs_of_pos (by linarith),
    Real.log_div (by linarith) ha.ne', Real.log_div (by linarith) hb.ne']
  ring

theorem dInf_add_defect_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ dInf (a + b) - dInf a - dInf b := by
  rw [dInf_add_defect ha hb]
  have h1 : 0 ≤ Real.log ((a + b) / a) :=
    Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
  have h2 : 0 ≤ Real.log ((a + b) / b) :=
    Real.log_nonneg (by rw [le_div_iff₀ hb]; linarith)
  positivity

theorem wInf_eq (a b : ℝ) : wInf a b = a * b * (Real.log |b| - Real.log |a|) := by
  unfold wInf dInf; ring

/-- Leg change at ∞ costs exactly the entropy carry (analogue of `wr_leg_change`). -/
theorem wInf_leg_change (a b : ℝ) :
    wInf a (a + b) = wInf a b + a * (dInf (a + b) - dInf a - dInf b) := by
  unfold wInf; ring

/-- Uniqueness: a Leibniz map on (0,∞), continuous there, is λ · x log x. -/
theorem leibniz_unique (f : ℝ → ℝ) (hc : ContinuousOn f (Set.Ioi 0))
    (hL : ∀ x y, 0 < x → 0 < y → f (x * y) = x * f y + y * f x) :
    ∀ x, 0 < x → f x = (f (Real.exp 1) / Real.exp 1) * (x * Real.log x) := by
  -- g t = f (exp t) / exp t is a continuous additive map ℝ → ℝ
  let g : ℝ →+ ℝ :=
    { toFun := fun t => f (Real.exp t) / Real.exp t
      map_zero' := by
        have := hL 1 1 one_pos one_pos
        simp only [mul_one, one_mul] at this
        simp only [Real.exp_zero, div_one]; linarith
      map_add' := by
        intro s t
        simp only [Real.exp_add]
        rw [hL _ _ (Real.exp_pos s) (Real.exp_pos t)]
        field_simp
        ring }
  have gc : Continuous g := by
    show Continuous fun t => f (Real.exp t) / Real.exp t
    refine Continuous.div ?_ Real.continuous_exp (fun t => (Real.exp_pos t).ne')
    exact hc.comp_continuous Real.continuous_exp (fun t => Real.exp_pos t)
  have glin : ∀ t, g t = t * g 1 := by
    intro t
    have := map_real_smul g gc t 1
    simpa [smul_eq_mul] using this
  intro x hx
  have h := glin (Real.log x)
  simp only [g, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Real.exp_log hx] at h
  rw [div_eq_iff hx.ne'] at h
  rw [h]; ring

/-- Buium's δ_p x = (x − x^p)/p, renormalised by p/(p−1), tends to −x log x as p → 1:
the archimedean candidate is the "p = 1" member of the Buium family. -/
theorem buium_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun p : ℝ => (x - x ^ p) / (p - 1)) (𝓝[≠] 1) (𝓝 (-(x * Real.log x))) := by
  have hd : HasDerivAt (fun p : ℝ => x ^ p) (x ^ (1 : ℝ) * Real.log x) 1 :=
    (hasStrictDerivAt_const_rpow hx 1).hasDerivAt
  have ht := hd.tendsto_slope
  rw [Real.rpow_one] at ht
  have : (fun p : ℝ => (x - x ^ p) / (p - 1)) = fun p => -(slope (fun p : ℝ => x ^ p) 1 p) := by
    funext p
    rw [slope_def_field, Real.rpow_one]
    ring
  rw [this]
  exact ht.neg

end AdelesModPrimes.DeltaInfinity

#print axioms AdelesModPrimes.DeltaInfinity.dInf_mul
#print axioms AdelesModPrimes.DeltaInfinity.dInf_add_defect
#print axioms AdelesModPrimes.DeltaInfinity.dInf_add_defect_nonneg
#print axioms AdelesModPrimes.DeltaInfinity.wInf_eq
#print axioms AdelesModPrimes.DeltaInfinity.wInf_leg_change
#print axioms AdelesModPrimes.DeltaInfinity.leibniz_unique
#print axioms AdelesModPrimes.DeltaInfinity.buium_limit
