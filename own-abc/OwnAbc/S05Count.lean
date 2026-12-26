import Mathlib

/-!
# Step 5g. The Siegel count closes at the level-`j` parameters (the harmonic Witt gain)

Status: **ours** (Mathlib only). Human proof §5 "Count", with the harmonic gain of
`research/harmonic-witt-gain` (gap 1).

The count compares, in characteristic `p`, the number of Witt-digit monomials available (`N`, plus the gain
`T·H_m` from equipartition over the `m` Witt tails, `H_m` the harmonic number) with the number of conditions
(`3(D + i)` plus a tail `3E`). At the parameters of level `j` (`m = 2^h`, `D = 10t(2h+5)`, `i = 5t`,
`N = 2D + 77t`, temperature `T = 20t / log 2`) the inequality is

  `3(D + i) + 3E ≤ N + (T H_m − 2)`.

Why it closes. `D = 20th + 50t` and `T H_m ≥ T(h log 2 + 0.5692) = 20th + 0.5692 T`: the Witt gain pays exactly
the `20th` that the depth `h` costs in `D`. That is the reason the Witt depth must grow like `2^h` with `h ∝ j`:
without `H_m` the `20th` term is unpaid. The rest is constants: `E = m e^(−D/T)(−T log(1 − e^(−i/T)) + T/i)`,
and `m e^(−D/T) = 2^(−5/2)`, `e^(−i/T) = 2^(−1/4)`, so `3E ≤ 0.9812 T + 3.07`; with `T ≤ 28.854 t` everything
fits once `t ≥ 45` (here `t ≥ 1000`). The harmonic bound `H_(2^h) ≥ h log 2 + 0.5692` is checked by hand for
`h ≤ 5` and, for `h ≥ 6`, from the increasing sequence `H_n − log(n+1)` (Mathlib's `eulerMascheroniSeq`) at
`n = 64`.
-/

namespace OwnAbc.Count

open Real

/-- Release `expLog_2`. -/
noncomputable def expLog (m D i : ℕ) (T : ℝ) : ℝ :=
  m * Real.exp (-D / T) * (-T * Real.log (1 - Real.exp (-i / T)) + T / i)

/-- Release `ParWidthFactorialBoundTestData`: the Siegel count closes. -/
def CountCloses (q m D i N : ℕ) (T : ℝ) : Prop :=
  q * (D + i : ℝ) + q * expLog m D i T ≤ N + (q - 2 : ℝ) * (T * (harmonic m : ℝ) - 2)

/-- Release `CardConditionLogCondition_2`. -/
def CountClosesAtLevel : Prop := ∀ h t : ℕ, 1000 ≤ t →
  CountCloses 3 (2 ^ h) (10 * t * (2 * h + 5)) (5 * t) (2 * (10 * t * (2 * h + 5)) + 77 * t) (20 * t / Real.log 2)

lemma harmonic_64 : ((harmonic 64 : ℚ) : ℝ) ≥ 4.74389 := by
  have : harmonic 64 ≥ (4.74389 : ℚ) := by
    simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have e : (4.74389 : ℝ) = ((4.74389 : ℚ) : ℝ) := by norm_num
  rw [e]; exact_mod_cast this

lemma log_65_le : Real.log 65 ≤ 6 * Real.log 2 + 1 / 64 := by
  have h64 : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
  have : Real.log (65 / 64) ≤ 65 / 64 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), h64] at this
  linarith

/-- The harmonic gain: `H_(2^h) ≥ h log 2 + 0.5692`. -/
lemma harmonic_two_pow (h : ℕ) : (h : ℝ) * Real.log 2 + 0.5692 ≤ (harmonic (2 ^ h) : ℝ) := by
  have hl := Real.log_two_lt_d9
  rcases lt_or_ge h 6 with hh | hh
  · interval_cases h <;>
    · simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
      norm_num <;> linarith
  · have hm : 64 ≤ 2 ^ h := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hh)
    have hmono := strictMono_eulerMascheroniSeq.monotone hm
    simp only [eulerMascheroniSeq] at hmono
    have h1 : (h : ℝ) * Real.log 2 ≤ Real.log (((2 ^ h : ℕ) : ℝ) + 1) := by
      rw [← Real.log_pow]
      apply Real.log_le_log (by positivity)
      push_cast; linarith
    have h2 := log_65_le
    have h3 := harmonic_64
    push_cast at h1 hmono
    rw [show (64 : ℝ) + 1 = 65 by norm_num] at hmono
    linarith

lemma sqrt_two_bound {s : ℝ} (hs : 0 < s) (h2 : s ^ 2 = 2) : 1.41421 ≤ s := by
  by_contra h; push Not at h; nlinarith

lemma fourth_root_bound {y : ℝ} (hy : 0 < y) (h2 : y ^ 4 = 2) : 1.1887 ≤ y := by
  by_contra h; push Not at h
  have : y ^ 4 < 1.1887 ^ 4 := by gcongr
  norm_num at this; linarith

lemma exp_185 : (6.3012 : ℝ) ≤ Real.exp 1.85 := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
  simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
  norm_num

/-- **Step 5g.** -/
theorem countClosesAtLevel : CountClosesAtLevel := by
  intro h t ht
  set L := Real.log 2 with hL
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  have hLpos : 0 < L := by linarith
  have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have ht' : (1000 : ℝ) ≤ t := by exact_mod_cast ht
  set T : ℝ := 20 * t / L with hT
  have hTpos : 0 < T := by positivity
  have hTL : T * L = 20 * t := by rw [hT]; field_simp
  have hTle : T ≤ 28.854 * t := by
    rw [hT, div_le_iff₀ hLpos]; nlinarith
  -- the two exponentials
  have hDT : -((10 * t * (2 * h + 5) : ℕ) : ℝ) / T = -((2 * h + 5) * L / 2) := by
    rw [hT]; push_cast; field_simp; ring
  have hiT : -((5 * t : ℕ) : ℝ) / T = -(L / 4) := by
    rw [hT]; push_cast; field_simp; ring
  have hTi : T / ((5 * t : ℕ) : ℝ) = 4 / L := by
    rw [hT]; push_cast; field_simp; ring
  -- `m e^(−D/T) = 2^(−5/2) ≤ 0.17678`
  have hmexp : (((2 ^ h : ℕ) : ℝ)) * Real.exp (-((2 * h + 5) * L / 2)) ≤ 0.17678 := by
    set s := Real.exp (L / 2) with hs
    have hspos : 0 < s := Real.exp_pos _
    have hs2 : s ^ 2 = 2 := by
      rw [hs, ← Real.exp_nat_mul, hL, show ((2 : ℕ) : ℝ) * (Real.log 2 / 2) = Real.log 2 by push_cast; ring]
      exact Real.exp_log (by norm_num)
    have hsb := sqrt_two_bound hspos hs2
    have e1 : (((2 ^ h : ℕ) : ℝ)) = s ^ (2 * h) := by push_cast; rw [pow_mul, hs2]
    have e2 : Real.exp (-((2 * h + 5) * L / 2)) = (s ^ (2 * h + 5))⁻¹ := by
      rw [hs, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
    rw [e1, e2, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hspos.ne'), one_mul]
    have : (1.41421 : ℝ) ^ 5 ≤ s ^ 5 := by gcongr
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num at this ⊢; linarith
  -- `−log(1 − e^(−i/T)) ≤ 1.85`
  have hlog : -Real.log (1 - Real.exp (-(L / 4))) ≤ 1.85 := by
    set y := Real.exp (L / 4) with hy
    have hypos : 0 < y := Real.exp_pos _
    have hy4 : y ^ 4 = 2 := by
      rw [hy, ← Real.exp_nat_mul, hL, show ((4 : ℕ) : ℝ) * (Real.log 2 / 4) = Real.log 2 by push_cast; ring]
      exact Real.exp_log (by norm_num)
    have hyb := fourth_root_bound hypos hy4
    have hinv : Real.exp (-(L / 4)) = y⁻¹ := by rw [hy, Real.exp_neg]
    rw [hinv]
    have h1 : (0.1587 : ℝ) ≤ 1 - y⁻¹ := by
      have : y⁻¹ ≤ (1.1887 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hyb
      norm_num at this ⊢; linarith
    have h2 : Real.log 0.1587 ≤ Real.log (1 - y⁻¹) := Real.log_le_log (by norm_num) h1
    have h3 : -1.85 ≤ Real.log 0.1587 := by
      rw [Real.le_log_iff_exp_le (by norm_num), Real.exp_neg]
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := exp_185
      norm_num at this ⊢; linarith
    linarith
  -- the tail `E`
  have hE : expLog (2 ^ h) (10 * t * (2 * h + 5)) (5 * t) T ≤ 0.17678 * (1.85 * T + 4 / L) := by
    unfold expLog
    rw [hDT, hiT, hTi]
    have hb : -T * Real.log (1 - Real.exp (-(L / 4))) + 4 / L ≤ 1.85 * T + 4 / L := by nlinarith
    have hb0 : 0 ≤ -T * Real.log (1 - Real.exp (-(L / 4))) + 4 / L := by
      have : Real.log (1 - Real.exp (-(L / 4))) ≤ 0 := by
        apply Real.log_nonpos
        · have := Real.exp_lt_exp.mpr (show -(L / 4) < 0 by linarith); rw [Real.exp_zero] at this; linarith [Real.exp_pos (-(L/4))]
        · linarith [Real.exp_pos (-(L / 4))]
      have : 0 ≤ 4 / L := by positivity
      nlinarith
    have hm0 : 0 ≤ (((2 ^ h : ℕ) : ℝ)) * Real.exp (-((2 * h + 5) * L / 2)) := by positivity
    calc _ ≤ 0.17678 * (-T * Real.log (1 - Real.exp (-(L / 4))) + 4 / L) :=
          mul_le_mul_of_nonneg_right hmexp hb0
      _ ≤ _ := by nlinarith
  -- the harmonic gain
  have hH := harmonic_two_pow h
  have hTH : T * ((h : ℝ) * L + 0.5692) ≤ T * (harmonic (2 ^ h) : ℝ) := mul_le_mul_of_nonneg_left hH hTpos.le
  have h4L : 4 / L ≤ 5.7709 := by rw [div_le_iff₀ hLpos]; nlinarith
  -- assemble
  unfold CountCloses
  push_cast
  have e : T * ((h : ℝ) * L + 0.5692) = 20 * t * h + 0.5692 * T := by
    rw [mul_add, ← hTL]; ring
  rw [e] at hTH
  nlinarith

end OwnAbc.Count
