import OwnAbc.Statement

/-!
# Step 1. Radical bounds above a cutoff give abc

Status: **ours** (Mathlib only). Human proof §1.

The proof establishes, for each level `j ≥ 2`, a *radical bound above a cutoff*: once `log c ≥ B_j`,
`(1 − 1/j) log c < log rad(abc)`. This step turns the level `j = n + 2` into abc with exponent `1 + 1/(n+1)`.

Two cases.
* `log c ≥ B`. Then `log c < (n+2)/(n+1) · log rad = (1 + 1/(n+1)) log rad`, so `c < rad^(1+ε)`.
* `log c < B`. Then `c < e^B < 4^B = 2^(2B)`, and `2B ≤ 2 · tower 2 x ≤ tower 2 (x+1)`, so `c` is below the constant
  `tower 3 (x+1) = 2^(tower 2 (x+1))`; and `rad^(1+ε) ≥ 1`.

The constant is whatever tower bounds the cutoff; the arithmetic that the actual cutoffs `B_j` sit below
`tower 2 (12j + 65)` is a separate (imported) step.
-/

namespace OwnAbc

/-- `2 · tower 2 x ≤ tower 2 (x + 1)`. -/
lemma two_mul_tower_two_le (x : ℕ) : 2 * tower 2 x ≤ tower 2 (x + 1) := by
  simp only [tower]
  rw [← pow_succ']
  apply Nat.pow_le_pow_right (by norm_num)
  rw [pow_succ]
  have : 1 ≤ 2 ^ x := Nat.one_le_two_pow
  omega

/-- `e^B ≤ 2^(2B)` for natural `B`. -/
lemma exp_le_two_pow (B : ℕ) : Real.exp B ≤ (2 : ℝ) ^ (2 * B) := by
  have h1 : Real.exp 1 ≤ 4 := by
    have := Real.exp_one_lt_d9; linarith
  calc Real.exp B = Real.exp 1 ^ B := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ 4 ^ B := pow_le_pow_left₀ (Real.exp_pos 1).le h1 B
    _ = (2 : ℝ) ^ (2 * B) := by rw [pow_mul]; norm_num

/-- **Step 1.** A radical bound at level `n + 2` above a cutoff `B ≤ tower 2 x` gives abc with exponent
`1 + 1/(n+1)` and constant `tower 3 (x + 1)`. -/
theorem abc_of_radicalBound (n B x : ℕ) (hB : B ≤ tower 2 x) (hR : RadicalBoundAbove (n + 2) B) :
    AbcAt (1 / (n + 1)) (tower 3 (x + 1) : ℕ) := by
  intro a b c ha hb hab habc
  have hc : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  set R : ℝ := (rad (a * b * c) : ℝ) with hRdef
  have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.mpr (rad_pos _)
  have hRpos : (0 : ℝ) < R := by linarith
  have hε : (0 : ℝ) ≤ 1 + 1 / ((n : ℝ) + 1) := by positivity
  have hRpow : (1 : ℝ) ≤ R ^ (1 + 1 / ((n : ℝ) + 1)) := Real.one_le_rpow hR1 hε
  -- the constant is at least `2^(2B)` and at least 1
  have hK : (2 : ℝ) ^ (2 * B) ≤ ((tower 3 (x + 1) : ℕ) : ℝ) := by
    have : 2 * B ≤ tower 2 (x + 1) := le_trans (by omega) (two_mul_tower_two_le x)
    have h2 : tower 3 (x + 1) = 2 ^ tower 2 (x + 1) := rfl
    rw [h2]; push_cast
    exact pow_le_pow_right₀ (by norm_num) this
  have hK1 : (1 : ℝ) ≤ ((tower 3 (x + 1) : ℕ) : ℝ) := le_trans (one_le_pow₀ (by norm_num)) hK
  by_cases hlog : (B : ℝ) ≤ Real.log c
  · -- large `c`: the radical bound
    have h := hR a b c ha hb hab habc hlog
    push_cast at h
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have key : Real.log c < (1 + 1 / ((n : ℝ) + 1)) * Real.log R := by
      have e1 : (1 - 1 / ((n : ℝ) + 2)) = ((n : ℝ) + 1) / ((n : ℝ) + 2) := by field_simp; ring
      have e2 : (1 + 1 / ((n : ℝ) + 1)) = ((n : ℝ) + 2) / ((n : ℝ) + 1) := by field_simp; ring
      rw [e1] at h; rw [e2]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at h
      rw [div_mul_eq_mul_div, lt_div_iff₀ hn]
      rw [hRdef]; linarith
    have : (c : ℝ) < R ^ (1 + 1 / ((n : ℝ) + 1)) := by
      rw [Real.rpow_def_of_pos hRpos, ← Real.exp_log hc]
      apply Real.exp_lt_exp.mpr
      linarith
    calc (c : ℝ) ≤ R ^ (1 + 1 / ((n : ℝ) + 1)) := this.le
      _ = 1 * R ^ (1 + 1 / ((n : ℝ) + 1)) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hK1 (by linarith)
  · -- small `c`: below the constant
    push Not at hlog
    have : (c : ℝ) < (2 : ℝ) ^ (2 * B) := by
      calc (c : ℝ) = Real.exp (Real.log c) := (Real.exp_log hc).symm
        _ < Real.exp B := Real.exp_lt_exp.mpr hlog
        _ ≤ _ := exp_le_two_pow B
    calc (c : ℝ) ≤ ((tower 3 (x + 1) : ℕ) : ℝ) := by linarith
      _ = ((tower 3 (x + 1) : ℕ) : ℝ) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hRpow (by linarith)

end OwnAbc
