import CarryFlatModel.Tau

/-!
# Exact small `τ` values and rational log bounds

All logarithm bounds come from `log 2 ∈ (0.6931471803, 0.6931471808)` (Mathlib) and integer
comparisons `aⁿ < 2ᵐ`. No floating point enters any proof.
-/

open Finset Real

namespace CarryFlatModel

lemma log_lt_of_pow_lt {a : ℕ} (n m : ℕ) (hn : 0 < n) (ha : 0 < a) (h : a ^ n < 2 ^ m) :
    Real.log a < (m : ℝ) / n * Real.log 2 := by
  have h' : ((a : ℝ)) ^ n < (2 : ℝ) ^ m := by exact_mod_cast h
  have := Real.log_lt_log (by positivity) h'
  rw [Real.log_pow, Real.log_pow] at this
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_mul_eq_mul_div, lt_div_iff₀ hn']
  linarith

lemma lt_log_of_lt_pow {a : ℕ} (n m : ℕ) (hn : 0 < n) (h : 2 ^ m < a ^ n) :
    (m : ℝ) / n * Real.log 2 < Real.log a := by
  have h' : (2 : ℝ) ^ m < ((a : ℝ)) ^ n := by exact_mod_cast h
  have := Real.log_lt_log (by positivity) h'
  rw [Real.log_pow, Real.log_pow] at this
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_mul_eq_mul_div, div_lt_iff₀ hn']
  linarith

lemma log3_lo : 19 / 12 * Real.log 2 < Real.log 3 := by
  have := lt_log_of_lt_pow (a := 3) 12 19 (by norm_num) (by norm_num); norm_num at this; linarith
lemma log3_hi : Real.log 3 < 27 / 17 * Real.log 2 := by
  have := log_lt_of_pow_lt (a := 3) 17 27 (by norm_num) (by norm_num) (by norm_num)
  norm_num at this; linarith
lemma log5_lo : 23 / 10 * Real.log 2 < Real.log 5 := by
  have := lt_log_of_lt_pow (a := 5) 10 23 (by norm_num) (by norm_num); norm_num at this; linarith
lemma log5_hi : Real.log 5 < 7 / 3 * Real.log 2 := by
  have := log_lt_of_pow_lt (a := 5) 3 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num at this; linarith
lemma log7_lo : 14 / 5 * Real.log 2 < Real.log 7 := by
  have := lt_log_of_lt_pow (a := 7) 5 14 (by norm_num) (by norm_num); norm_num at this; linarith
lemma log7_hi : Real.log 7 < 31 / 11 * Real.log 2 := by
  have := log_lt_of_pow_lt (a := 7) 11 31 (by norm_num) (by norm_num) (by norm_num)
  norm_num at this; linarith

/-- `h(m/N) = log N - (m/N) log m - ((N-m)/N) log (N-m)`. -/
lemma binEntropy_div (m N : ℝ) (hm : 0 < m) (hmN : m < N) :
    binEntropy (m / N) = Real.log N - m / N * Real.log m - (N - m) / N * Real.log (N - m) := by
  have hN : 0 < N := by linarith
  have hNm : 0 < N - m := by linarith
  rw [binEntropy, inv_div, show 1 - m / N = (N - m) / N by field_simp, inv_div,
    Real.log_div hN.ne' hm.ne', Real.log_div hN.ne' hNm.ne']
  field_simp
  ring

lemma log4 : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
lemma log8 : Real.log 8 = 3 * Real.log 2 := by
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
lemma log6 : Real.log 6 = Real.log 2 + Real.log 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

lemma tau_2_1 : tau 2 1 = Real.log 2 / 2 := by
  simp [tau, Finset.sum_range_succ]

lemma tau_2_2 : tau 2 2 = 5 / 4 * Real.log 2 - 3 / 8 * Real.log 3 := by
  simp only [tau]; norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  rw [show (3 : ℝ) / 4 = 1 - 1 / 4 by norm_num, binEntropy_one_sub,
    show (1 : ℝ) / 2 = 2⁻¹ by norm_num, binEntropy_two_inv, binEntropy_div 1 4 (by norm_num) (by norm_num)]
  rw [show (4 : ℝ) - 1 = 3 by norm_num, log4]
  simp
  ring

lemma tau_3_1 : tau 3 1 = 2 / 3 * (Real.log 3 - 2 / 3 * Real.log 2) := by
  simp only [tau]; norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  rw [show (2 : ℝ) / 3 = 1 - 1 / 3 by norm_num, binEntropy_one_sub,
    binEntropy_div 1 3 (by norm_num) (by norm_num)]
  rw [show (3 : ℝ) - 1 = 2 by norm_num]
  simp
  ring

lemma tau_4_1 : tau 4 1 = 5 / 4 * Real.log 2 - 3 / 8 * Real.log 3 := by
  simp only [tau]; norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  rw [show (3 : ℝ) / 4 = 1 - 1 / 4 by norm_num, binEntropy_one_sub,
    show (1 : ℝ) / 2 = 2⁻¹ by norm_num, binEntropy_two_inv,
    binEntropy_div 1 4 (by norm_num) (by norm_num)]
  rw [show (4 : ℝ) - 1 = 3 by norm_num, log4]
  simp
  ring

lemma tau_2_3 : tau 2 3 =
    (17 * Real.log 2 - 9 / 4 * Real.log 3 - 5 / 4 * Real.log 5 - 7 / 4 * Real.log 7) / 8 := by
  simp only [tau]; norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  rw [show (5 : ℝ) / 8 = 1 - 3 / 8 by norm_num, binEntropy_one_sub,
    show (3 : ℝ) / 4 = 1 - 1 / 4 by norm_num, binEntropy_one_sub,
    show (7 : ℝ) / 8 = 1 - 1 / 8 by norm_num, binEntropy_one_sub,
    show (1 : ℝ) / 2 = 2⁻¹ by norm_num, binEntropy_two_inv,
    binEntropy_div 1 8 (by norm_num) (by norm_num), binEntropy_div 3 8 (by norm_num) (by norm_num),
    binEntropy_div 1 4 (by norm_num) (by norm_num)]
  rw [show (8 : ℝ) - 1 = 7 by norm_num, show (8 : ℝ) - 3 = 5 by norm_num,
    show (4 : ℝ) - 1 = 3 by norm_num, log4, log8]
  simp
  ring

end CarryFlatModel
