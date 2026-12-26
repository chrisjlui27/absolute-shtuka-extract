import Mathlib

/-!
# CAT(1) carriers for the angle metric on the partitions of a 4-point set (round 4, `cat-carrier`)

Points: the 14 non-trivial partitions of uniform `{0,1,2,3}`; angle `θ = arccos (I/√(H H'))`.
`D` = discrete partition, `b_i` the three `{2,2}` partitions, `W` the six `{2,1,1}`, `A` the four
`{3,1}`.  `α := arccos (1/√3)`.

Formalised (all exact):
1. `cmp_angle_Wb_own`, `cmp_angle_Wb_other`, `cmp_angle_WW` : the spherical comparison angles at
   `D` (cosines `1/√3`, `-1/√3`, `-1/3`), and `angle_sum_pi` : `α + arccos(-1/√3) = π`
   (this is what forces the triangles `(W, b_own, b_other)` to be flat in any CAT(1) carrier).
2. `median_tight`, `median_rigid` : the comparison median of an equilateral triangle of side `2α`
   is exactly `π - α`; hence (monotonicity) any CAT(1) space of directions at `D` must realise
   all the W–W angles as exactly `2α`.
3. `alpha_gt_quarter_pi` and `directions_not_graphlike` : **the space of directions at `D` cannot be
   1-dimensional** (a CAT(1) metric graph / any space where triangles of perimeter `< 2π` are
   tripods), with `π/4 < a < π/2`: two tripods force `d(b₁,b₂) ≤ 2π - 4α < π`.  Consequently no 2-dimensional
   piecewise-spherical complex carries the angle metric.
4. `tripod_sphere_model` : closed-form identities showing that the 10 points `D, b_i, W` sit
   exactly in the CAT(1) space `tripod * S²` (`cos δ = 3/√10`, `cos h = √30/6`).
-/

open Real

namespace AdelesModPrimes.CatCarrier

lemma sqrt3_pos : (0:ℝ) < √3 := by positivity
lemma sq_sqrt3 : √3 * √3 = (3:ℝ) := Real.mul_self_sqrt (by norm_num)
lemma sq_sqrt2 : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)

/-! ### 1. Comparison angles at `D` -/

/-- `cos θ(W,D) = √3/2`, `sin = 1/2`; `cos θ(b,D) = sin θ(b,D) = 1/√2`; `cos θ(W,b_own) = √(2/3)`
written as `√2/√3`.  Comparison angle at `D` has cosine `1/√3`. -/
theorem cmp_angle_Wb_own :
    (√2 / √3 - (√3 / 2) * (1 / √2)) / ((1 / 2) * (1 / √2)) = 1 / √3 := by
  have h3 := sq_sqrt3; have h2 := sq_sqrt2
  have p3 : 0 < √3 := sqrt3_pos; have p2 : (0:ℝ) < √2 := by positivity
  field_simp
  nlinarith [h3, h2]

/-- `cos θ(W01,b02) = I/√(H_W H_b) = (1/2)/√(3/2) = 1/(√2·√3)`; comparison cosine `-1/√3`. -/
theorem cmp_angle_Wb_other :
    (1 / (√2 * √3) - (√3 / 2) * (1 / √2)) / ((1 / 2) * (1 / √2)) = -(1 / √3) := by
  have h3 := sq_sqrt3; have h2 := sq_sqrt2
  have p3 : 0 < √3 := sqrt3_pos; have p2 : (0:ℝ) < √2 := by positivity
  field_simp
  nlinarith [h3, h2]

/-- `cos θ(W,W') = I/H_W = 2/3`; comparison cosine at `D` is `-1/3 = cos (2α)`. -/
theorem cmp_angle_WW : ((2:ℝ)/3 - (√3/2) * (√3/2)) / ((1/2) * (1/2)) = -1/3 := by
  have h3 := sq_sqrt3
  rw [show √3 / 2 * (√3 / 2) = (3:ℝ) / 4 by nlinarith [h3]]; norm_num

theorem cos_two_alpha : cos (2 * arccos (1 / √3)) = -1/3 := by
  rw [cos_two_mul, cos_arccos (by
      have : 0 < 1/√3 := by positivity
      linarith) (by
      rw [div_le_one sqrt3_pos]; exact Real.le_sqrt_of_sq_le (by norm_num))]
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- The two comparison angles of `W01` at `D` (to its own `b` and to another `b`) add up to `π`. -/
theorem angle_sum_pi : arccos (1 / √3) + arccos (-(1 / √3)) = π := by
  rw [Real.arccos_neg]; ring

/-! ### 2. The median of the `2α`-equilateral triangle is `π - α` (rigidity) -/

/-- spherical median formula `cos m = (cos x + cos y)/(2 cos(ℓ/2))` with `x = y = ℓ = 2α`. -/
theorem median_tight : (2 * (-1/3 : ℝ)) / (2 * (1 / √3)) = -(1 / √3) := by
  have h3 := sq_sqrt3; have p3 := sqrt3_pos
  field_simp; nlinarith [h3]

/-- Rigidity: if `cos x, cos y ≥ cos 2α = -1/3` (angles at most `2α`) and the median is at least
`π - α`, i.e. `(cos x + cos y)/(2/√3) ≤ -1/√3`, then `cos x = cos y = -1/3`. -/
theorem median_rigid (cx cy : ℝ) (hx : -1/3 ≤ cx) (hy : -1/3 ≤ cy)
    (hm : (cx + cy) / (2 * (1 / √3)) ≤ -(1 / √3)) : cx = -1/3 ∧ cy = -1/3 := by
  have p3 := sqrt3_pos; have h3 := sq_sqrt3
  have hpos : 0 < 2 * (1 / √3) := by positivity
  rw [div_le_iff₀ hpos] at hm
  have : cx + cy ≤ -2/3 := by
    have e : -(1 / √3) * (2 * (1 / √3)) = -2/3 := by field_simp; nlinarith [h3]
    linarith
  constructor <;> linarith

/-! ### 3. The space of directions at `D` is not graph-like -/

theorem alpha_gt_quarter_pi : π / 4 < arccos (1 / √3) := by
  have hq : arccos (√2 / 2) = π / 4 := by
    rw [← Real.cos_pi_div_four]; exact Real.arccos_cos (by positivity) (by linarith [pi_pos])
  rw [← hq]
  apply Real.arccos_lt_arccos
  · have : 0 < 1/√3 := by positivity
    linarith
  · -- 1/√3 < √2/2  ⇔  2 < √2 √3 ⇔ 4 < 6
    have p3 := sqrt3_pos; have p2 : (0:ℝ) < √2 := by positivity
    rw [div_lt_div_iff₀ p3 (by norm_num)]
    have : √2 * √3 = √6 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
    rw [this]
    have : (2:ℝ) < √6 := by
      rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · have : (√2/2:ℝ) ≤ 1 := by
      have : √2 ≤ 2 := by
        rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    exact this

/-- **Directions at `D` are not graph-like.**  Abstract setting: a symmetric distance `d` with
the triangle inequality, points `b₁ b₂ w₁ w₂` with the forced angles
(`d b₁ b₂ = π`, `d w₁ b₁ = d w₂ b₂ = a`, `d w₁ b₂ = d w₂ b₁ = π - a`, `d w₁ w₂ = 2a`), and two
tripod centres `c, c'` on the (unique) geodesic `[w₁,w₂]` (as in a CAT(1) metric graph, where every
triangle of perimeter `< 2π` is a tripod).  Then `π/4 < a` is impossible. -/
theorem directions_not_graphlike {P : Type*} (d : P → P → ℝ)
    (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (b₁ b₂ w₁ w₂ c c' : P) (a : ℝ) (ha : π / 4 < a) (ha2 : a < π / 2)
    (hbb : d b₁ b₂ = π) (h11 : d w₁ b₁ = a) (h22 : d w₂ b₂ = a)
    (h12 : d w₁ b₂ = π - a) (h21 : d w₂ b₁ = π - a) (hww : d w₁ w₂ = 2 * a)
    -- tripod (w₁,w₂,b₂) with centre c ; tripod (w₁,w₂,b₁) with centre c'
    (hc1 : d w₁ c = (d w₁ w₂ + d w₁ b₂ - d w₂ b₂) / 2)
    (hc2 : d b₂ c = (d w₁ b₂ + d w₂ b₂ - d w₁ w₂) / 2)
    (hc'1 : d w₁ c' = (d w₁ w₂ + d w₁ b₁ - d w₂ b₁) / 2)
    (hc'2 : d b₁ c' = (d w₁ b₁ + d w₂ b₁ - d w₁ w₂) / 2)
    (hcc : d c' c = |d w₁ c - d w₁ c'|)
    (symm : ∀ x y, d x y = d y x) : False := by
  have h1 := tri b₁ c' b₂
  have h2 := tri c' c b₂
  rw [hbb] at h1
  rw [hcc, hc1, hc'1, hww, h12, h22, h11, h21] at h2
  rw [hc'2, h11, h21, hww] at h1
  rw [symm c b₂, hc2, h12, h22, hww] at h2
  rw [abs_of_nonneg (by linarith)] at h2
  linarith

theorem alpha_lt_half_pi : arccos (1 / √3) < π / 2 := by
  rw [Real.arccos_lt_pi_div_two]; positivity

/-- Specialisation to the forced angles at `D` (`a = α = arccos (1/√3)`). -/
theorem directions_at_D_not_graphlike {P : Type*} (d : P → P → ℝ)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) (symm : ∀ x y, d x y = d y x)
    (b₁ b₂ w₁ w₂ c c' : P)
    (hbb : d b₁ b₂ = π) (h11 : d w₁ b₁ = arccos (1 / √3)) (h22 : d w₂ b₂ = arccos (1 / √3))
    (h12 : d w₁ b₂ = π - arccos (1 / √3)) (h21 : d w₂ b₁ = π - arccos (1 / √3))
    (hww : d w₁ w₂ = 2 * arccos (1 / √3))
    (hc1 : d w₁ c = (d w₁ w₂ + d w₁ b₂ - d w₂ b₂) / 2)
    (hc2 : d b₂ c = (d w₁ b₂ + d w₂ b₂ - d w₁ w₂) / 2)
    (hc'1 : d w₁ c' = (d w₁ w₂ + d w₁ b₁ - d w₂ b₁) / 2)
    (hc'2 : d b₁ c' = (d w₁ b₁ + d w₂ b₁ - d w₁ w₂) / 2)
    (hcc : d c' c = |d w₁ c - d w₁ c'|) : False :=
  directions_not_graphlike d tri b₁ b₂ w₁ w₂ c c' _ alpha_gt_quarter_pi alpha_lt_half_pi
    hbb h11 h22 h12 h21 hww hc1 hc2 hc'1 hc'2 hcc symm

/-! ### 4. The 10-point sub-configuration sits exactly in `tripod * S²` -/

/-- Closed forms: `cos δ = 3/√10`, `sin δ = 1/√10` (`δ = arctan (1/3)`, position of the kite foot
`p_i` on the leg `[D,b_i]`), `cos h = √30/6`, `sin h = 1/√6` (height of `W` over `p_i`).
In `tripod * S²`, `cos d((τ,z,t),(τ',z',t')) = cos t cos t' cos d_T + sin t sin t' ⟨z,z'⟩`.
The identities below are the five distance types `W–D`, `W–b_own`, `W–b_other`, `W–W'` (same leg,
opposite `z`), `W–W'` (different legs, orthogonal `z`). -/
theorem tripod_sphere_model :
    (√30/6) * (3/√10) = √3/2 ∧                                   -- W–D
    (√30/6) * ((3/√10 + 1/√10) / √2) = √2/√3 ∧                   -- W–b_own  (leg dist π/4-δ)
    (√30/6) * ((3/√10 - 1/√10) / √2) = 1/(√2*√3) ∧               -- W–b_other (π/4+δ)
    (√30/6)^2 - (1/√6)^2 = 2/3 ∧                                 -- W01–W23
    (√30/6)^2 * ((3/√10)^2 - (1/√10)^2) = 2/3 := by           -- W01–W02 (dist 2δ, z ⊥)
  have s30 : √30 * √30 = (30:ℝ) := Real.mul_self_sqrt (by norm_num)
  have s10 : √10 * √10 = (10:ℝ) := Real.mul_self_sqrt (by norm_num)
  have s6 : √6 * √6 = (6:ℝ) := Real.mul_self_sqrt (by norm_num)
  have s3 := sq_sqrt3; have s2 := sq_sqrt2
  have p10 : (0:ℝ) < √10 := by positivity
  have p6 : (0:ℝ) < √6 := by positivity
  have p3 := sqrt3_pos; have p2 : (0:ℝ) < √2 := by positivity
  have e30 : √30 = √3 * √10 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have e10 : √10 = √2 * √5 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have s5 : √5 * √5 = (5:ℝ) := Real.mul_self_sqrt (by norm_num)
  have p5 : (0:ℝ) < √5 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e30]; field_simp; ring
  · rw [e30, e10]; field_simp; nlinarith [s3, s2, s5]
  · rw [e30, e10]; field_simp; nlinarith [s3, s2, s5]
  · rw [div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  · rw [div_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num

end AdelesModPrimes.CatCarrier

#print axioms AdelesModPrimes.CatCarrier.angle_sum_pi
#print axioms AdelesModPrimes.CatCarrier.cmp_angle_Wb_own
#print axioms AdelesModPrimes.CatCarrier.cmp_angle_Wb_other
#print axioms AdelesModPrimes.CatCarrier.cos_two_alpha
#print axioms AdelesModPrimes.CatCarrier.median_rigid
#print axioms AdelesModPrimes.CatCarrier.alpha_gt_quarter_pi
#print axioms AdelesModPrimes.CatCarrier.directions_not_graphlike
#print axioms AdelesModPrimes.CatCarrier.tripod_sphere_model
#print axioms AdelesModPrimes.CatCarrier.directions_at_D_not_graphlike
