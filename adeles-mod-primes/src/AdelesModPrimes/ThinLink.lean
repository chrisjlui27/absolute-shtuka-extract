import Mathlib

/-!
# The thin-link problem at ℤ/4 has no solution (round 6, `thin-link`)

Units: entropies in units of `log 2`; `x := H_A = 2 - (3/4) log₂ 3` for the `{3,1}` partitions.
`Γ` is the 13×13 matrix of comparison angles at the finest partition `D`.

Arithmetic core of the obstruction (the CAT(1) geometry is in the memo):

1. `right_angle` / `tight_median` : with `a = √x`, `b = √(2-x)` one has
   `cos Γ(A,W_near) = a/(√3 b)`, `cos Γ(A,W_far) = -b/(√3 a)`, `cos Γ(A,b) = (a²-b²)/(2ab)`.
   Their product is `-1/3 = cos 2α` (right angle at `A`), and `cos Γ(A,b)` is exactly the
   comparison median `(cos γ₋ + cos γ₊)/(2 cos α)` (so every triangle `(A, W₋ᵢ, W₊ᵢ)` is flat).
2. `chain_poly` : `cos δ₂ > 1 - 2 cos² δₐ` ⇔ `8x³-16x²+4x+3 < 0` ⇔ `4x²-2x-1 > 0` (for `x < 3/2`),
   where `cos² δₐ = (2x-1)/(3-2x)` and `cos δ₂ = (4u+4x-7)/(4u-3)`, `u = x(2-x)`.
3. `golden_lt_xA` : `(1+√5)/4 < x`, from `3^29 < 2^46` (and `√5 < 65/29`).
4. `two_arccos_add_arccos_lt_pi` and `thin_link_chain` : `2 δₐ + δ₂ < π` at `x = xA`
   (the transverse-angle chain that contradicts the antipodality `ω₃⁺ ⟂ ω₃⁻ = π`).
-/

open Real

namespace AdelesModPrimes.ThinLink

/-- Right angle at `A`: `cos γ₋ · cos γ₊ = -1/3 = cos 2α`. -/
theorem right_angle (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (a / (√3 * b)) * (-(b / (√3 * a))) = -1 / 3 := by
  have h3 : √3 * √3 = (3:ℝ) := Real.mul_self_sqrt (by norm_num)
  have hs : (0:ℝ) < √3 := by positivity
  field_simp
  nlinarith [h3]

/-- Tight median: `(cos γ₋ + cos γ₊)/(2 cos α)` with `cos α = 1/√3` equals `(a²-b²)/(2ab)`,
which is `cos Γ(A,b) = (x-1)/√(x(2-x))` since `a² - b² = 2x - 2`. -/
theorem tight_median (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (a / (√3 * b) + (-(b / (√3 * a)))) / (2 * (1 / √3)) = (a ^ 2 - b ^ 2) / (2 * a * b) := by
  have hs : (0:ℝ) < √3 := by positivity
  field_simp
  ring

theorem chain_poly_factor (x : ℝ) :
    8 * x ^ 3 - 16 * x ^ 2 + 4 * x + 3 = (2 * x - 3) * (4 * x ^ 2 - 2 * x - 1) := by ring

/-- The chain inequality `cos δ₂ > 1 - 2cos²δₐ`, in closed form. -/
theorem chain_poly (x : ℝ) (h1 : 1 / 2 < x) (h2 : x < 1) (hg : 0 < 4 * x ^ 2 - 2 * x - 1) :
    (5 - 6 * x) / (3 - 2 * x) <
      (4 * (x * (2 - x)) + 4 * x - 7) / (4 * (x * (2 - x)) - 3) := by
  have hd1 : 0 < 3 - 2 * x := by linarith
  have hd2 : 0 < 4 * (x * (2 - x)) - 3 := by nlinarith
  rw [div_lt_div_iff₀ hd1 hd2]
  nlinarith [hg, mul_pos hg (show (0:ℝ) < 3 - 2 * x by linarith)]

/-- `1 - 2·(2x-1)/(3-2x) = (5-6x)/(3-2x)`. -/
theorem one_sub_two_ca_sq (x : ℝ) (h : x < 3 / 2) :
    1 - 2 * ((2 * x - 1) / (3 - 2 * x)) = (5 - 6 * x) / (3 - 2 * x) := by
  have hd : (3 - 2 * x) ≠ 0 := by intro h'; linarith
  field_simp
  ring

/-- `x := H_A / log 2`. -/
noncomputable def xA : ℝ := 2 - (3 / 4) * (Real.log 3 / Real.log 2)

lemma log2_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- `29 log 3 < 46 log 2`, i.e. `3^29 < 2^46`. -/
theorem log3_29_lt_log2_46 : 29 * Real.log 3 < 46 * Real.log 2 := by
  have h1 : Real.log ((3:ℝ) ^ 29) < Real.log ((2:ℝ) ^ 46) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  linarith

theorem xA_gt : (65:ℝ) / 116 + 1 / 4 < xA := by
  -- 2 - (3/4)(46/29) = 2 - 69/58 = 47/58 = 65/116 + 1/4 ; strict since log₂3 < 46/29
  have hl := log2_pos'
  have h := log3_29_lt_log2_46
  have hq : Real.log 3 / Real.log 2 < 46 / 29 := by
    rw [div_lt_iff₀ hl]; linarith
  unfold xA
  linarith

theorem sqrt5_lt : √5 < (65:ℝ) / 29 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- The golden threshold: `(1+√5)/4 < x`, certified by `3^29 < 2^46`. -/
theorem golden_lt_xA : (1 + √5) / 4 < xA := by
  have := xA_gt
  have := sqrt5_lt
  linarith

theorem xA_lt_one : xA < 1 := by
  have hl := log2_pos'
  have h1 : Real.log ((2:ℝ) ^ 4) < Real.log ((3:ℝ) ^ 3) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  have hq : 4 / 3 < Real.log 3 / Real.log 2 := by
    rw [lt_div_iff₀ hl]; linarith
  unfold xA; linarith

theorem golden_poly_pos : 0 < 4 * xA ^ 2 - 2 * xA - 1 := by
  have hg := golden_lt_xA
  have h5 : √5 * √5 = (5:ℝ) := Real.mul_self_sqrt (by norm_num)
  have h5p : 0 ≤ √5 := Real.sqrt_nonneg 5
  -- 4x²-2x-1 = 4 (x - (1+√5)/4)(x - (1-√5)/4)
  have hfac : 4 * xA ^ 2 - 2 * xA - 1 = 4 * (xA - (1 + √5) / 4) * (xA - (1 - √5) / 4) := by
    nlinarith [h5]
  rw [hfac]
  have : 0 < xA - (1 + √5) / 4 := by linarith
  have : 0 < xA - (1 - √5) / 4 := by linarith
  positivity

/-- If `0 ≤ ca ≤ 1` and `c₂ > 1 - 2 ca²` (with `c₂ ≤ 1`), then `2 arccos ca + arccos c₂ < π`. -/
theorem two_arccos_add_arccos_lt_pi (ca c2 : ℝ) (h0 : 0 ≤ ca) (h1 : ca ≤ 1)
    (hc2 : c2 ≤ 1) (h : 1 - 2 * ca ^ 2 < c2) :
    2 * Real.arccos ca + Real.arccos c2 < π := by
  set t := Real.arccos ca with ht
  have ht0 : 0 ≤ t := Real.arccos_nonneg ca
  have htpi : t ≤ π / 2 := Real.arccos_le_pi_div_two.mpr h0
  have hcos : Real.cos t = ca := Real.cos_arccos (by linarith) h1
  -- cos (π - 2t) = -cos 2t = 1 - 2 cos² t
  have hc : Real.cos (π - 2 * t) = 1 - 2 * ca ^ 2 := by
    rw [Real.cos_pi_sub, Real.cos_two_mul, hcos]; ring
  have hmem0 : 0 ≤ π - 2 * t := by linarith
  have hmem1 : π - 2 * t ≤ π := by linarith
  have harc : Real.arccos (1 - 2 * ca ^ 2) = π - 2 * t := by
    rw [← hc]; exact Real.arccos_cos hmem0 hmem1
  have hlow : -1 ≤ 1 - 2 * ca ^ 2 := by nlinarith
  have hlt : Real.arccos c2 < Real.arccos (1 - 2 * ca ^ 2) :=
    Real.arccos_lt_arccos hlow h hc2
  linarith

/-- The transverse chain at `x = xA`:
`2 arccos √((2x-1)/(3-2x)) + arccos ((4u+4x-7)/(4u-3)) < π`, `u = x(2-x)`. -/
theorem thin_link_chain :
    2 * Real.arccos (√((2 * xA - 1) / (3 - 2 * xA))) +
      Real.arccos ((4 * (xA * (2 - xA)) + 4 * xA - 7) / (4 * (xA * (2 - xA)) - 3)) < π := by
  have hg := golden_lt_xA
  have hx1 := xA_lt_one
  have h5 : (2:ℝ) < √5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhalf : 1 / 2 < xA := by linarith
  have hd1 : 0 < 3 - 2 * xA := by linarith
  have hnum : 0 ≤ (2 * xA - 1) / (3 - 2 * xA) := div_nonneg (by linarith) hd1.le
  have hle1 : (2 * xA - 1) / (3 - 2 * xA) ≤ 1 := by
    rw [div_le_one hd1]; linarith
  have hca0 : 0 ≤ √((2 * xA - 1) / (3 - 2 * xA)) := Real.sqrt_nonneg _
  have hca1 : √((2 * xA - 1) / (3 - 2 * xA)) ≤ 1 := by
    rw [Real.sqrt_le_one]; exact hle1
  have hsq : (√((2 * xA - 1) / (3 - 2 * xA))) ^ 2 = (2 * xA - 1) / (3 - 2 * xA) :=
    Real.sq_sqrt hnum
  have hd2 : 0 < 4 * (xA * (2 - xA)) - 3 := by nlinarith
  have hc2le : (4 * (xA * (2 - xA)) + 4 * xA - 7) / (4 * (xA * (2 - xA)) - 3) ≤ 1 := by
    rw [div_le_one hd2]; linarith
  apply two_arccos_add_arccos_lt_pi _ _ hca0 hca1 hc2le
  rw [hsq, one_sub_two_ca_sq xA (by linarith)]
  exact chain_poly xA hhalf hx1 golden_poly_pos

end AdelesModPrimes.ThinLink

#print axioms AdelesModPrimes.ThinLink.right_angle
#print axioms AdelesModPrimes.ThinLink.tight_median
#print axioms AdelesModPrimes.ThinLink.chain_poly
#print axioms AdelesModPrimes.ThinLink.golden_lt_xA
#print axioms AdelesModPrimes.ThinLink.two_arccos_add_arccos_lt_pi
#print axioms AdelesModPrimes.ThinLink.thin_link_chain
