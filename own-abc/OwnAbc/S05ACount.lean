import Mathlib

/-!
# Step 5a, the count: Gibbs weights on Witt tails

Status: **ours** (Mathlib only). `step5a-math.md`, §1'; the harmonic Witt gain of `research/harmonic-witt-gain`.

A tail `α : Fin m → ℕ` gives digit `j+1` the exponent `α j`; its height is `ht α = Σ p^(j+1) α_j` and its weight
`wt α = Σ (j+1) p^(j+1) α_j`. Put `x = e^(−1/(T p^m))` and `Z = Σ_α x^(wt α)`. The weights factor over the digits,
so `Z = Π_j (1 − r_j)⁻¹` with `r_j = x^((j+1) p^(j+1))`, and the mean height is
`μ = Σ_j p^(j+1) r_j/(1 − r_j) ≥ p^m (T H_m − 2)` (equipartition: digit `j+1` has mean height `≈ T p^m/(j+1)`).
-/

noncomputable section

namespace OwnAbc.Step5A

open scoped ENNReal
open Real

/-- Sums over `Fin m → ℕ` of products factor. -/
theorem tsum_pi_prod : ∀ (m : ℕ) (f : Fin m → ℕ → ℝ≥0∞),
    ∑' α : Fin m → ℕ, ∏ j, f j (α j) = ∏ j, ∑' k, f j k
  | 0, f => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact tsum_eq_single (fun i => Fin.elim0 i) fun b hb => absurd (Subsingleton.elim _ _) hb
  | m + 1, f => by
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => ℕ).tsum_eq, ENNReal.tsum_prod', Fin.prod_univ_succ]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_succ]
    simp_rw [ENNReal.tsum_mul_left]
    rw [tsum_pi_prod m fun j => f j.succ, ENNReal.tsum_mul_right]

variable (p m : ℕ) (T : ℝ)

/-- The height of a tail. -/
def ht {m : ℕ} (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, p ^ ((j : ℕ) + 1) * α j

/-- The weight of a tail: Witt index times height. -/
def wt {m : ℕ} (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, ((j : ℕ) + 1) * p ^ ((j : ℕ) + 1) * α j

/-- The Gibbs base `x = e^(−1/(T p^m))`. -/
def xT : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-1 / (T * p ^ m)))

/-- The partition function. -/
def Zs : ℝ≥0∞ := ∑' α : Fin m → ℕ, xT p m T ^ wt p α

/-- The digit ratio `r_j = x^((j+1) p^(j+1))`, as a real number. -/
def rr (j : ℕ) : ℝ := Real.exp (-((j + 1) * p ^ (j + 1) : ℝ) / (T * p ^ m))

theorem xT_pow (n : ℕ) : xT p m T ^ n = ENNReal.ofReal (Real.exp (-n / (T * p ^ m))) := by
  rw [xT, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 2; ring

theorem xT_pow_wt {m : ℕ} (α : Fin m → ℕ) :
    xT p m T ^ wt p α = ∏ j : Fin m, ENNReal.ofReal (rr p m T j) ^ α j := by
  rw [wt, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [pow_mul, xT_pow, rr]
  push_cast
  rfl

variable {p m T}

theorem rr_pos (j : ℕ) : 0 < rr p m T j := Real.exp_pos _

theorem rr_lt_one (hp : 2 ≤ p) (hT : 0 < T) (j : ℕ) : rr p m T j < 1 := by
  rw [rr, ← Real.exp_zero]
  refine Real.exp_lt_exp.2 ?_
  have : (0 : ℝ) < (j + 1) * p ^ (j + 1) := by positivity
  have : (0 : ℝ) < T * p ^ m := by positivity
  rw [neg_div]; exact neg_lt_zero.2 (by positivity)

theorem Zs_eq (hp : 2 ≤ p) (hT : 0 < T) :
    Zs p m T = ∏ j : Fin m, ENNReal.ofReal (1 - rr p m T j)⁻¹ := by
  rw [Zs]
  simp_rw [xT_pow_wt]
  rw [tsum_pi_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [ENNReal.tsum_geometric, ENNReal.ofReal_inv_of_pos (by linarith [rr_lt_one (m := m) hp hT j]),
    ENNReal.ofReal_sub _ (rr_pos j).le, ENNReal.ofReal_one]

theorem Zs_ne_zero (hp : 2 ≤ p) (hT : 0 < T) : Zs p m T ≠ 0 := by
  rw [Zs_eq hp hT, Finset.prod_ne_zero_iff]
  intro j _
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact inv_pos.2 (by linarith [rr_lt_one (m := m) hp hT j])

theorem Zs_ne_top (hp : 2 ≤ p) (hT : 0 < T) : Zs p m T ≠ ⊤ := by
  rw [Zs_eq hp hT]
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

/-- `Σ k r^k = (1 − r)⁻¹` and `Σ k·r^k = r/(1−r)·(1 − r)⁻¹`, for `0 ≤ r < 1`. -/
theorem tsum_geom_ofReal {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    ∑' k : ℕ, ENNReal.ofReal r ^ k = ENNReal.ofReal (1 - r)⁻¹ := by
  rw [ENNReal.tsum_geometric, ENNReal.ofReal_inv_of_pos (by linarith), ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one]

theorem tsum_mul_geom_ofReal {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    ∑' k : ℕ, (k : ℝ≥0∞) * ENNReal.ofReal r ^ k = ENNReal.ofReal (r / (1 - r)) * ENNReal.ofReal (1 - r)⁻¹ := by
  have hr : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have hs := (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
  have := ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs
  rw [tsum_coe_mul_geometric_of_norm_lt_one hr] at this
  rw [← ENNReal.ofReal_mul (div_nonneg h0 (by linarith))]
  rw [show r / (1 - r) * (1 - r)⁻¹ = r / (1 - r) ^ 2 by field_simp, this]
  refine tsum_congr fun k => ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow h0]

/-- The mean height, `μ = Σ_j p^(j+1) r_j/(1 − r_j)`. -/
def mu (p m : ℕ) (T : ℝ) : ℝ := ∑ j : Fin m, (p : ℝ) ^ ((j : ℕ) + 1) * (rr p m T j / (1 - rr p m T j))

theorem mu_nonneg (hp : 2 ≤ p) (hT : 0 < T) : 0 ≤ mu p m T :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by positivity)
    (div_nonneg (rr_pos j).le (by linarith [rr_lt_one (m := m) hp hT j]))

/-- **The mean height**: `Σ_α ht(α) x^wt(α) = μ Z`. -/
theorem tsum_ht (hp : 2 ≤ p) (hT : 0 < T) :
    ∑' α : Fin m → ℕ, (ht p α : ℝ≥0∞) * xT p m T ^ wt p α = ENNReal.ofReal (mu p m T) * Zs p m T := by
  classical
  have hterm : ∀ α : Fin m → ℕ, (ht p α : ℝ≥0∞) * xT p m T ^ wt p α =
      ∑ j : Fin m, ((p : ℝ≥0∞) ^ ((j : ℕ) + 1) *
        ∏ i : Fin m, (if i = j then (α i : ℝ≥0∞) else 1) * ENNReal.ofReal (rr p m T i) ^ α i) := by
    intro α
    rw [ht, xT_pow_wt, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ _)]
    push_cast; ring
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  simp_rw [ENNReal.tsum_mul_left]
  rw [mu, ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
    (f := fun j : Fin m => (p : ℝ) ^ ((j : ℕ) + 1) * (rr p m T j / (1 - rr p m T j))) (fun j _ => mul_nonneg
      (by positivity) (div_nonneg (rr_pos j).le (by linarith [rr_lt_one (m := m) hp hT j]))), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tsum_pi_prod m fun i k => (if i = j then (k : ℝ≥0∞) else 1) * ENNReal.ofReal (rr p m T i) ^ k,
    Zs_eq hp hT, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast,
    mul_assoc]
  congr 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [↓reduceIte]
  rw [tsum_mul_geom_ofReal (rr_pos j).le (rr_lt_one hp hT j), mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun i hi => ?_
  have hij : i ≠ j := Finset.ne_of_mem_erase hi
  simp only [hij, if_false, one_mul]
  exact tsum_geom_ofReal (rr_pos i).le (rr_lt_one hp hT i)

/-- `1/(e^u − 1) ≥ 1/u − 1`, in the form `e^(−u)/(1 − e^(−u)) ≥ 1/u − 1`. -/
theorem exp_ratio_ge {u : ℝ} (hu : 0 < u) : 1 / u - 1 ≤ Real.exp (-u) / (1 - Real.exp (-u)) := by
  have h1 : Real.exp (-u) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have h2 : 0 < 1 - Real.exp (-u) := by linarith
  have h3 : 1 - u ≤ Real.exp (-u) := by have := Real.add_one_le_exp (-u); linarith
  rw [div_sub_one hu.ne', div_le_div_iff₀ hu h2]
  nlinarith [Real.exp_pos (-u)]

theorem geom_sum_le (hp : 2 ≤ p) : ∀ m : ℕ, ∑ j : Fin m, (p : ℝ) ^ ((j : ℕ) + 1) ≤ 2 * (p : ℝ) ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    have := geom_sum_le hp m
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have : 2 * (p : ℝ) ^ m ≤ (p : ℝ) ^ (m + 1) := by rw [pow_succ]; nlinarith [pow_pos (by linarith : (0 : ℝ) < p) m]
    linarith

/-- **The harmonic Witt gain**: `μ ≥ p^m (T H_m − 2)`. -/
theorem mu_ge (hp : 2 ≤ p) (hT : 0 < T) : (p : ℝ) ^ m * (T * (harmonic m : ℝ) - 2) ≤ mu p m T := by
  have hpos : (0 : ℝ) < p := by have : (2 : ℝ) ≤ p := by exact_mod_cast hp
                                linarith
  have hterm : ∀ j : Fin m, T * (p : ℝ) ^ m / ((j : ℕ) + 1) - (p : ℝ) ^ ((j : ℕ) + 1) ≤
      (p : ℝ) ^ ((j : ℕ) + 1) * (rr p m T j / (1 - rr p m T j)) := by
    intro j
    have hu : 0 < ((j : ℕ) + 1 : ℝ) * (p : ℝ) ^ ((j : ℕ) + 1) / (T * (p : ℝ) ^ m) := by positivity
    have := exp_ratio_ge hu
    rw [show -(((j : ℕ) + 1 : ℝ) * (p : ℝ) ^ ((j : ℕ) + 1) / (T * (p : ℝ) ^ m)) =
      -(((j : ℕ) + 1 : ℝ) * (p : ℝ) ^ ((j : ℕ) + 1)) / (T * (p : ℝ) ^ m) by ring] at this
    have hpj : (0 : ℝ) < (p : ℝ) ^ ((j : ℕ) + 1) := by positivity
    have key := mul_le_mul_of_nonneg_left this hpj.le
    calc T * (p : ℝ) ^ m / ((j : ℕ) + 1) - (p : ℝ) ^ ((j : ℕ) + 1)
        = (p : ℝ) ^ ((j : ℕ) + 1) * (1 / (((j : ℕ) + 1 : ℝ) * (p : ℝ) ^ ((j : ℕ) + 1) / (T * (p : ℝ) ^ m)) - 1) := by
          field_simp
      _ ≤ _ := key
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
  rw [Finset.sum_sub_distrib] at hsum
  have hH : ∑ j : Fin m, T * (p : ℝ) ^ m / ((j : ℕ) + 1) = (p : ℝ) ^ m * T * (harmonic m : ℝ) := by
    rw [harmonic, Rat.cast_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [hH] at hsum
  have := geom_sum_le hp m
  rw [mu]; nlinarith

end OwnAbc.Step5A
