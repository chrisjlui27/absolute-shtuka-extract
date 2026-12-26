import Mathlib

/-!
# Link69: prime-power laws for the comparison angles at the finest variable D (round 6, link-6-9)

Uniform `ℤ/m`, entropies `H`, mutual information `I`, `L = H(D) = log m`.
The spherical comparison angle at `D` in the triangle `(P, D, Q)` has
`cos ∠_D(P,Q) = (L·I - H_P H_Q) / √(H_P H_Q (L-H_P)(L-H_Q))`  (`cosD` below).

* `tangent_numerator`: the law-of-cosines numerator has the sign of `L·I - H_P·H_Q`.
* `meridian_sum`: for an antipodal (grid) pair `b, b'` (`H_b + H_b' = L`) the two cosines add up to
  `L (I_b + I_b' - H_P)/…`, so the angles add up to `≥ π`, with equality iff `I_b + I_b' = H_P`
  (conditional independence of `b, b'` given `P`).
* `orth_numerator`: `W ≥ b`, `W' ≥ b'`, `W ∧ W' = D` ⇒ the "z-vectors" are orthogonal.
* `building_angle`: for coset partitions of an affine structure on `ℤ/p^k` the prime `p` cancels.
* `bessel_ratio`: `cos² ∠(a,W) / sin² ∠(W,b)` closed form (the factor `H_W` cancels).
* `link_sum_four`: in the 4-leg join model `{4 points} * S^n` at `ℤ/9` the cosines to the four
  `W_i` sum to `≤ 2 sin t`.
* Arithmetic cores: `z9_point_obtuse` (`3^3 < 2^5`), `z9_bessel_pos` (`2^3 < 3^2`),
  `z9_bessel3_pos` (`2^11 < 3^7`), `z6_*` (`6^4 < 5^5`, `5^25 < 6^24`), `z8_*` (`2^18 < 7^7`,
  `7^7 < 2^20`).
-/

noncomputable section
open Real

/-- comparison cosine at `D`. -/
def cosD (L HP HQ I : ℝ) : ℝ := (L * I - HP * HQ) / √(HP * HQ * (L - HP) * (L - HQ))

/-- The spherical law-of-cosines numerator `cos θ_PQ - cos θ_PD cos θ_QD` equals
`(L I - H_P H_Q)/(L √(H_P H_Q))`; hence the angle at `D` is obtuse iff `L·I < H_P·H_Q`. -/
theorem tangent_numerator (L HP HQ I : ℝ) (hL : 0 < L) (hP : 0 < HP) (hQ : 0 < HQ) :
    I / √(HP * HQ) - √(HP / L) * √(HQ / L) = (L * I - HP * HQ) / (L * √(HP * HQ)) := by
  have hs : 0 < √(HP * HQ) := Real.sqrt_pos.2 (by positivity)
  have h1 : √(HP / L) * √(HQ / L) = √(HP * HQ) / L := by
    rw [← Real.sqrt_mul (by positivity), show HP / L * (HQ / L) = (HP * HQ) / L ^ 2 by ring,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq hL.le]
  rw [h1]
  have hss : √(HP * HQ) * √(HP * HQ) = HP * HQ := Real.mul_self_sqrt (by positivity)
  field_simp
  nlinarith [hss]

theorem tangent_obtuse_iff (L HP HQ I : ℝ) (hL : 0 < L) (hP : 0 < HP) (hQ : 0 < HQ) :
    I / √(HP * HQ) - √(HP / L) * √(HQ / L) < 0 ↔ L * I < HP * HQ := by
  rw [tangent_numerator L HP HQ I hL hP hQ]
  have hs : 0 < L * √(HP * HQ) := mul_pos hL (Real.sqrt_pos.2 (by positivity))
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact absurd h (not_lt.2 (div_nonneg (by linarith) hs.le))
  · intro h; exact div_neg_of_neg_of_pos (by linarith) hs

/-- Meridian law: for an antipodal pair (`H_b + H_b' = L`) the two comparison cosines at `D`
add up to `L (I_b + I_b' - H_P) / √(H_P H_b (L - H_P) H_b')`. -/
theorem meridian_sum (L HP Hb Hb' Ib Ib' : ℝ) (hsum : Hb + Hb' = L) :
    cosD L HP Hb Ib + cosD L HP Hb' Ib' =
      L * (Ib + Ib' - HP) / √(HP * Hb * (L - HP) * Hb') := by
  unfold cosD
  have e1 : HP * Hb * (L - HP) * (L - Hb) = HP * Hb * (L - HP) * Hb' := by
    rw [show L - Hb = Hb' by linarith]
  have e2 : HP * Hb' * (L - HP) * (L - Hb') = HP * Hb * (L - HP) * Hb' := by
    rw [show L - Hb' = Hb by linarith]; ring
  rw [e1, e2, ← add_div]
  congr 1
  rw [← hsum]; ring

/-- Consequence: the cosine sum is `≤ 0` (so the two angles add up to `≥ π`) iff `I_b + I_b' ≤ H_P`,
and is `0` (angles add up to exactly `π`: `P` pinned on the meridian) iff `I_b + I_b' = H_P`. -/
theorem meridian_sum_nonpos (L HP Hb Hb' Ib Ib' : ℝ) (hsum : Hb + Hb' = L) (hL : 0 < L)
    (hI : Ib + Ib' ≤ HP) : cosD L HP Hb Ib + cosD L HP Hb' Ib' ≤ 0 := by
  rw [meridian_sum L HP Hb Hb' Ib Ib' hsum]
  apply div_nonpos_of_nonpos_of_nonneg
  · nlinarith
  · exact Real.sqrt_nonneg _

theorem cos_add_nonpos_iff (x y : ℝ) (hx : 0 < x) (hxπ : x < π) (hy : 0 ≤ y) (hyπ : y ≤ π) :
    cos x + cos y ≤ 0 ↔ π ≤ x + y := by
  have key : cos x + cos y = 2 * cos ((x + y) / 2) * cos ((x - y) / 2) := by
    rw [Real.cos_add_cos]
  have hc2 : 0 < cos ((x - y) / 2) := by
    apply Real.cos_pos_of_mem_Ioo; constructor <;> linarith [Real.pi_pos]
  rw [key]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    have : 0 < cos ((x + y) / 2) := by
      apply Real.cos_pos_of_mem_Ioo; constructor <;> linarith [Real.pi_pos]
    nlinarith [mul_pos this hc2]
  · intro h
    have : cos ((x + y) / 2) ≤ 0 := by
      apply Real.cos_nonpos_of_pi_div_two_le_of_le <;> linarith [Real.pi_pos]
    nlinarith [hc2]

/-- Orthogonality of the z-vectors: if `I(W;W') = H_W + H_W' - L` (i.e. `W ∧ W' = D`) then the
law-of-cosines numerator is `-(L - H_W)(L - H_W')`. -/
theorem orth_numerator (L HW HW' : ℝ) :
    L * (HW + HW' - L) - HW * HW' = -((L - HW) * (L - HW')) := by ring

/-- Coset partitions of an affine structure on `ℤ/p^k`: with `H = a ℓ`, `H' = b ℓ`, `I = c ℓ`,
`L = k ℓ` (`ℓ = log p`), the comparison cosine at `D` does not depend on `p`:
it is the Tits-building (type `A_{k-1}`) value `(k c - a b)/√(a b (k-a)(k-b))`. -/
theorem building_angle (ℓ k a b c : ℝ) (hℓ : 0 < ℓ) :
    cosD (k * ℓ) (a * ℓ) (b * ℓ) (c * ℓ) = (k * c - a * b) / √(a * b * (k - a) * (k - b)) := by
  unfold cosD
  have h1 : a * ℓ * (b * ℓ) * (k * ℓ - a * ℓ) * (k * ℓ - b * ℓ)
      = (ℓ ^ 2) ^ 2 * (a * b * (k - a) * (k - b)) := by ring
  rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have h2 : k * ℓ * (c * ℓ) - a * ℓ * (b * ℓ) = ℓ ^ 2 * (k * c - a * b) := by ring
  rw [h2, mul_div_mul_left _ _ (by positivity)]

/-- Bessel ratio.  `cos² t = H_b(L-H_W)/(H_W(L-H_b))`, `cos² ∠(a,W) = H_a(L-H_W)/(H_W(L-H_a))`;
then `cos²∠(a,W) / sin² t = H_a (L-H_W)(L-H_b) / (L (H_W - H_b)(L - H_a))` (the `H_W` cancels). -/
theorem bessel_ratio (L Ha Hb Hw : ℝ) (hw : 0 < Hw) (hbL : Hb < L) (haL : Ha < L) (hwb : Hb < Hw)
    (hL : 0 < L) :
    (Ha * (L - Hw) / (Hw * (L - Ha))) / (1 - Hb * (L - Hw) / (Hw * (L - Hb)))
      = Ha * (L - Hw) * (L - Hb) / (L * (Hw - Hb) * (L - Ha)) := by
  have h1 : 0 < L - Hb := by linarith
  have h2 : 0 < L - Ha := by linarith
  have h3 : 0 < Hw - Hb := by linarith
  have hden : 1 - Hb * (L - Hw) / (Hw * (L - Hb)) = L * (Hw - Hb) / (Hw * (L - Hb)) := by
    field_simp; ring
  rw [hden]
  field_simp

/-- Four-leg join model at `ℤ/9`: a point `c = (e_k, ζ, τ)`, `C = cos τ ≥ 0`, `S = sin τ ∈ [0,1]`,
`ζ_i = ⟨ζ, z_i⟩` with `Σ ζ_i² ≤ 1`; `W_i = (e_i, z_i, t)` (`ct = cos t ≥ 0`, `st = sin t ≥ 0`).
Then `Σ_i cos d(c, W_i) = (1 - 3) C ct + S st Σ ζ_i ≤ 2 st`. -/
theorem link_sum_four (C S ct st u0 u1 u2 u3 : ℝ) (hC : 0 ≤ C) (hS : 0 ≤ S) (hS1 : S ≤ 1)
    (hct : 0 ≤ ct) (hst : 0 ≤ st) (hu : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 ≤ 1) :
    (C * ct + S * st * u0) + (-C * ct + S * st * u1) + (-C * ct + S * st * u2)
      + (-C * ct + S * st * u3) ≤ 2 * st := by
  have hsum : u0 + u1 + u2 + u3 ≤ 2 := by
    nlinarith [sq_nonneg (u0 - 1/2), sq_nonneg (u1 - 1/2), sq_nonneg (u2 - 1/2),
      sq_nonneg (u3 - 1/2)]
  have hCc : 0 ≤ C * ct := mul_nonneg hC hct
  have : S * st * (u0 + u1 + u2 + u3) ≤ 2 * st := by
    by_cases hneg : u0 + u1 + u2 + u3 ≤ 0
    · nlinarith [mul_nonneg hS hst]
    · push Not at hneg
      have : S * st ≤ st := by nlinarith
      nlinarith [mul_nonneg hS hst]
  nlinarith

/-! ## Arithmetic cores (prime-power comparisons) -/

lemma l2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
lemma l3pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

lemma log_lt_of_pow {x y : ℝ} {a b : ℕ} (hx : 0 < x) (h : x ^ a < y ^ b) :
    (a : ℝ) * Real.log x < (b : ℝ) * Real.log y := by
  have := Real.log_lt_log (by positivity) h
  rwa [Real.log_pow, Real.log_pow] at this

lemma log9 : Real.log 9 = 2 * Real.log 3 := by
  rw [show (9:ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
lemma log8 : Real.log 8 = 3 * Real.log 2 := by
  rw [show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num

/-- `3^3 < 2^5`. -/
theorem three_log3_lt_five_log2 : 3 * Real.log 3 < 5 * Real.log 2 := by
  have := log_lt_of_pow (x := 3) (y := 2) (a := 3) (b := 5) (by norm_num) (by norm_num)
  push_cast at this; linarith

/-- `2^3 < 3^2`. -/
theorem three_log2_lt_two_log3 : 3 * Real.log 2 < 2 * Real.log 3 := by
  have := log_lt_of_pow (x := 2) (y := 3) (a := 3) (b := 2) (by norm_num) (by norm_num)
  push_cast at this; linarith

/-- `2^11 < 3^7`. -/
theorem eleven_log2_lt_seven_log3 : 11 * Real.log 2 < 7 * Real.log 3 := by
  have := log_lt_of_pow (x := 2) (y := 3) (a := 11) (b := 7) (by norm_num) (by norm_num)
  push_cast at this; linarith

/-- `g(n) = n log n - (n-1) log(n-1)` (`= n · H(point indicator on ℤ/n)`). -/
def gfun (n : ℝ) : ℝ := n * Real.log n - (n - 1) * Real.log (n - 1)

lemma g9 : gfun 9 = 18 * Real.log 3 - 24 * Real.log 2 := by
  unfold gfun; rw [show (9:ℝ) - 1 = 8 by norm_num, log9, log8]; ring
lemma g3 : gfun 3 = 3 * Real.log 3 - 2 * Real.log 2 := by
  unfold gfun; rw [show (3:ℝ) - 1 = 2 by norm_num]

/-- ℤ/9, point indicator `a` vs `b = n mod 3` (blocks of size `s = 3`): the tangent form
`g(9)·S_b - 9 log 9 · g(3)` (with `S_b = Σ q log q = 9 log 3`) equals `36 log 3 (3 log 3 - 5 log 2)`,
negative because `3^3 < 2^5`: the comparison angle at `D` is obtuse. -/
theorem z9_point_obtuse :
    gfun 9 * (9 * Real.log 3) - 9 * Real.log 9 * gfun 3 < 0 := by
  rw [g9, g3, log9]
  have h := three_log3_lt_five_log2
  have h3 := l3pos
  nlinarith [mul_pos h3 (by linarith : (0:ℝ) < 5 * Real.log 2 - 3 * Real.log 3)]

/-- ℤ/9, four legs (the affine plane `AG(2,3)`), Bessel form
`F = 4 g(9)(9 log 3 - g(3)) log 3 - g(3) log 9 · 8 log 8 = 48 log 3 (9 l3² - 12 l2 l3 - 2 l2²) > 0`
(`2^3 < 3^2` suffices): the point indicator cannot be attached to the join model. -/
theorem z9_bessel_pos :
    0 < 4 * gfun 9 * (9 * Real.log 3 - gfun 3) * Real.log 3
        - gfun 3 * Real.log 9 * (8 * Real.log 8) := by
  rw [g9, g3, log9, log8]
  have h := three_log2_lt_two_log3
  have h2 := l2pos
  have h3 := l3pos
  have key : 0 < 9 * Real.log 3 ^ 2 - 12 * Real.log 2 * Real.log 3 - 2 * Real.log 2 ^ 2 := by
    nlinarith [mul_pos h2 h2, mul_pos h2 h3]
  nlinarith [mul_pos h3 key]

/-- ℤ/9 with only three legs: `F₃ = 12 log 3 (27 l3² - 39 l2 l3 - 4 l2²) > 0` (`2^11 < 3^7`). -/
theorem z9_bessel3_pos :
    0 < 3 * gfun 9 * (9 * Real.log 3 - gfun 3) * Real.log 3
        - gfun 3 * Real.log 9 * (8 * Real.log 8) := by
  rw [g9, g3, log9, log8]
  have h := eleven_log2_lt_seven_log3
  have h2 := l2pos
  have h3 := l3pos
  have key : 0 < 27 * Real.log 3 ^ 2 - 39 * Real.log 2 * Real.log 3 - 4 * Real.log 2 ^ 2 := by
    nlinarith [mul_pos h2 h2, mul_pos h2 h3]
  nlinarith [mul_pos h3 key]

/-- ℤ/9 with two legs: `F₂ = -72 l3² (5 l2 - 3 l3) < 0` (`3^3 < 2^5`): no obstruction. -/
theorem z9_bessel2_neg :
    2 * gfun 9 * (9 * Real.log 3 - gfun 3) * Real.log 3
        - gfun 3 * Real.log 9 * (8 * Real.log 8) < 0 := by
  rw [g9, g3, log9, log8]
  have h := three_log3_lt_five_log2
  have h3 := l3pos
  nlinarith [mul_pos (mul_pos h3 h3) (by linarith : (0:ℝ) < 5 * Real.log 2 - 3 * Real.log 3)]

/-- ℤ/4, three legs: `F = 6 l2² (8 l2 - 5 l3) > 0` (`3^5 < 2^8`), the round-5 thinness. -/
theorem z4_bessel_pos :
    0 < 3 * gfun 4 * (4 * Real.log 2 - gfun 2) * Real.log 2
        - gfun 2 * Real.log 4 * (3 * Real.log 3) := by
  have l4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have e4 : gfun 4 = 8 * Real.log 2 - 3 * Real.log 3 := by
    unfold gfun; rw [show (4:ℝ) - 1 = 3 by norm_num, l4]; ring
  have e2 : gfun 2 = 2 * Real.log 2 := by
    unfold gfun; rw [show (2:ℝ) - 1 = 1 by norm_num, Real.log_one]; ring
  rw [e4, e2, l4]
  have h := log_lt_of_pow (x := 3) (y := 2) (a := 5) (b := 8) (by norm_num) (by norm_num)
  push_cast at h
  have h2 := l2pos
  nlinarith [mul_pos (mul_pos h2 h2) (by linarith : (0:ℝ) < 8 * Real.log 2 - 5 * Real.log 3)]

/-- ℤ/6, point vs `n mod 3` (`{2,2,2}`): obtuse iff `6^4 < 5^5` (true). -/
theorem z6_point_mod3 : 4 * Real.log 6 < 5 * Real.log 5 := by
  have := log_lt_of_pow (x := 6) (y := 5) (a := 4) (b := 5) (by norm_num) (by norm_num)
  push_cast at this; linarith

/-- ℤ/6, point vs `{4,2}` with the point in the 2-block: acute iff `5^25 < 6^24` (true). -/
theorem z6_point_42_acute : 25 * Real.log 5 < 24 * Real.log 6 := by
  have := log_lt_of_pow (x := 5) (y := 6) (a := 25) (b := 24) (by norm_num) (by norm_num)
  push_cast at this; linarith

/-- ℤ/8, point vs `n mod 4` (`{2,2,2,2}`): obtuse iff `2^18 < 7^7` (true). -/
theorem z8_point_mod4 : 18 * Real.log 2 < 7 * Real.log 7 := by
  have := log_lt_of_pow (x := 2) (y := 7) (a := 18) (b := 7) (by norm_num) (by norm_num)
  push_cast at this; linarith

/-- ℤ/8, point vs `{4,2,2}` with the point in a 2-block: acute iff `7^7 < 2^20` (true). -/
theorem z8_point_422_acute : 7 * Real.log 7 < 20 * Real.log 2 := by
  have := log_lt_of_pow (x := 7) (y := 2) (a := 7) (b := 20) (by norm_num) (by norm_num)
  push_cast at this; linarith

end

#print axioms tangent_obtuse_iff
#print axioms meridian_sum_nonpos
#print axioms cos_add_nonpos_iff
#print axioms orth_numerator
#print axioms building_angle
#print axioms bessel_ratio
#print axioms link_sum_four
#print axioms z9_point_obtuse
#print axioms z9_bessel_pos
#print axioms z9_bessel3_pos
#print axioms z9_bessel2_neg
#print axioms z4_bessel_pos
#print axioms z6_point_mod3
#print axioms z6_point_42_acute
#print axioms z8_point_mod4
#print axioms z8_point_422_acute
