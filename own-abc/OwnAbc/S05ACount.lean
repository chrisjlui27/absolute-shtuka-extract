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

/-! ## The tail lemma: `Σ_(ht α > g) x^(wt α) ≤ m x^g Z` -/

theorem xT_ne_zero (hT : 0 < T) : xT p m T ≠ 0 := by
  rw [xT, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos _

theorem xT_ne_top : xT p m T ≠ ⊤ := ENNReal.ofReal_ne_top

theorem xT_le_one (hp : 2 ≤ p) (hT : 0 < T) : xT p m T ≤ 1 := by
  rw [xT, ENNReal.ofReal_le_one, ← Real.exp_zero]
  refine Real.exp_le_exp.2 ?_
  have : (0 : ℝ) < T * p ^ m := by have : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
                                   positivity
  rw [neg_div]; exact neg_nonpos.2 (by positivity)

/-- Inner sum over the first digit: `Σ_(g < p a + h) x^(p a) ≤ x^g (x⁻¹)^h (1 − x^p)⁻¹`. -/
theorem first_digit_tail (X : ℝ≥0∞) (hX0 : X ≠ 0) (hXt : X ≠ ⊤) (hX1 : X ≤ 1) (hp : 1 ≤ p) (g h : ℕ) :
    ∑' a : ℕ, (if g < p * a + h then X ^ (p * a) else 0) ≤ X ^ g * X⁻¹ ^ h * (1 - X ^ p)⁻¹ := by
  classical
  have hex : ∃ a, g < p * a + h := ⟨g + 1, by nlinarith⟩
  obtain ⟨a0, ha0, hmin⟩ : ∃ a0, g < p * a0 + h ∧ ∀ a, g < p * a + h → a0 ≤ a :=
    ⟨Nat.find hex, Nat.find_spec hex, fun a h' => Nat.find_min' hex h'⟩
  have hcond : ∀ a, g < p * a + h ↔ a0 ≤ a := fun a =>
    ⟨hmin a, fun h' => by have := Nat.mul_le_mul_left p h'; omega⟩
  simp_rw [hcond]
  rw [← (ENNReal.summable).sum_add_tsum_nat_add' (k := a0)]
  rw [Finset.sum_eq_zero fun a ha => if_neg (by have := Finset.mem_range.1 ha; omega), zero_add]
  simp_rw [if_pos (Nat.le_add_left _ _)]
  rw [show (fun i => X ^ (p * (i + a0))) = fun i => X ^ (p * a0) * (X ^ p) ^ i by
    funext i; rw [← pow_mul, ← pow_add]; ring_nf]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  gcongr
  have hinv : X ^ h * X⁻¹ ^ h = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel hX0 hXt, one_pow]
  calc X ^ (p * a0) = X ^ (p * a0) * (X ^ h * X⁻¹ ^ h) := by rw [hinv, mul_one]
    _ = X ^ (p * a0 + h) * X⁻¹ ^ h := by rw [pow_add, mul_assoc]
    _ ≤ X ^ g * X⁻¹ ^ h :=
      mul_le_mul_left (pow_le_pow_right_of_le_one' hX1 ha0.le) _

/-- `Σ_β X^(Σ c_j β_j) = Π_j (1 − X^(c_j))⁻¹`. -/
theorem tsum_pow_lin {k : ℕ} (X : ℝ≥0∞) (c : Fin k → ℕ) :
    ∑' β : Fin k → ℕ, X ^ (∑ j, c j * β j) = ∏ j, (1 - X ^ c j)⁻¹ := by
  simp_rw [← Finset.prod_pow_eq_pow_sum, pow_mul]
  rw [tsum_pi_prod]
  exact Finset.prod_congr rfl fun j _ => ENNReal.tsum_geometric _

/-- `1 − y^k ≥ k y^k (1 − y)` on `[0, 1]`. -/
theorem one_sub_pow_ge {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (k : ℕ) :
    k * y ^ k * (1 - y) ≤ 1 - y ^ k := by
  have hg := geom_sum_mul y k
  have hs : (k : ℝ) * y ^ k ≤ ∑ i ∈ Finset.range k, y ^ i := by
    have := Finset.card_nsmul_le_sum (Finset.range k) (fun i => y ^ i) (y ^ k) fun i hi =>
      pow_le_pow_of_le_one h0 h1 (Finset.mem_range.1 hi).le
    simpa [nsmul_eq_mul] using this
  nlinarith

/-- The digit ratio: `(1 − y^k)⁻¹ ≤ ((k+1)/k)(1 − y^(k+1))⁻¹` for `0 ≤ y < 1`, `k ≥ 1`. -/
theorem ratio_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) {k : ℕ} (hk : 1 ≤ k) :
    (1 - ENNReal.ofReal y ^ k)⁻¹ ≤ ENNReal.ofReal ((k + 1) / k) * (1 - ENNReal.ofReal y ^ (k + 1))⁻¹ := by
  have hyk : y ^ k < 1 := pow_lt_one₀ h0 h1 (by omega)
  have hyk1 : y ^ (k + 1) < 1 := pow_lt_one₀ h0 h1 (by omega)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← ENNReal.ofReal_pow h0, ← ENNReal.ofReal_pow h0, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (pow_nonneg h0 _), ← ENNReal.ofReal_sub _ (pow_nonneg h0 _),
    ← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_inv_of_pos (by linarith),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have key := one_sub_pow_ge h0 h1.le k
  have ha : 0 < 1 - y ^ k := by linarith
  have hb : 0 < 1 - y ^ (k + 1) := by linarith
  rw [show ((k : ℝ) + 1) / k * (1 - y ^ (k + 1))⁻¹ = (k + 1) / (k * (1 - y ^ (k + 1))) by
    field_simp, inv_eq_one_div, div_le_div_iff₀ ha (by positivity)]
  have : y ^ (k + 1) = y ^ k * y := pow_succ _ _
  nlinarith

theorem prod_ratio : ∀ k : ℕ, ∏ j : Fin k, ENNReal.ofReal ((((j : ℕ) + 1 : ℕ) + 1 : ℝ) / ((j : ℕ) + 1 : ℕ)) = (k + 1 : ℕ)
  | 0 => by simp
  | k + 1 => by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [prod_ratio k]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
    congr 1
    push_cast
    field_simp

/-- **Tail lemma.** `Σ_(ht α > g) x^(wt α) ≤ m x^g Z`. -/
theorem tail_le (hp : 2 ≤ p) (hT : 0 < T) (g : ℕ) :
    ∑' α : Fin m → ℕ, (if g < ht p α then xT p m T ^ wt p α else 0) ≤ m * xT p m T ^ g * Zs p m T := by
  classical
  set X := xT p m T with hXdef
  have hX0 : X ≠ 0 := xT_ne_zero hT
  have hXt : X ≠ ⊤ := xT_ne_top
  have hX1 : X ≤ 1 := xT_le_one hp hT
  rcases m with _ | k
  · have : ∀ α : Fin 0 → ℕ, ht p α = 0 := fun α => by simp [ht]
    simp [this]
  -- split off digit 1
  let hS : (Fin k → ℕ) → ℕ := fun β => ∑ j : Fin k, p ^ ((j : ℕ) + 2) * β j
  let dS : (Fin k → ℕ) → ℕ := fun β => ∑ j : Fin k, ((j : ℕ) + 1) * p ^ ((j : ℕ) + 2) * β j
  have ht_cons : ∀ a β, ht p (Fin.cons a β : Fin (k + 1) → ℕ) = p * a + hS β := fun a β => by
    simp only [ht, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_succ, Fin.val_zero, hS]
    ring_nf
  have wt_cons : ∀ a β, wt p (Fin.cons a β : Fin (k + 1) → ℕ) = p * a + (hS β + dS β) := fun a β => by
    simp only [wt, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_succ, Fin.val_zero, hS, dS,
      ← Finset.sum_add_distrib]
    ring_nf
  have hsplit : ∀ F : (Fin (k + 1) → ℕ) → ℝ≥0∞, ∑' α, F α = ∑' β : Fin k → ℕ, ∑' a : ℕ, F (Fin.cons a β) := by
    intro F
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => ℕ).tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
    rfl
  -- the left side
  have hL : ∑' α : Fin (k + 1) → ℕ, (if g < ht p α then X ^ wt p α else 0) ≤
      X ^ g * (1 - X ^ p)⁻¹ * ∏ j : Fin k, (1 - X ^ (((j : ℕ) + 1) * p ^ ((j : ℕ) + 2)))⁻¹ := by
    rw [hsplit]
    simp_rw [ht_cons, wt_cons, pow_add X, ← ite_zero_mul]
    simp_rw [ENNReal.tsum_mul_right]
    calc ∑' β, (∑' a, if g < p * a + hS β then X ^ (p * a) else 0) * (X ^ hS β * X ^ dS β)
        ≤ ∑' β, X ^ g * X⁻¹ ^ hS β * (1 - X ^ p)⁻¹ * (X ^ hS β * X ^ dS β) := by
          gcongr with β
          exact first_digit_tail X hX0 hXt hX1 (by omega) g (hS β)
      _ = ∑' β, X ^ g * (1 - X ^ p)⁻¹ * X ^ dS β := by
          congr 1; funext β
          have : X⁻¹ ^ hS β * X ^ hS β = 1 := by
            rw [← mul_pow, ENNReal.inv_mul_cancel hX0 hXt, one_pow]
          calc X ^ g * X⁻¹ ^ hS β * (1 - X ^ p)⁻¹ * (X ^ hS β * X ^ dS β)
              = X ^ g * (1 - X ^ p)⁻¹ * X ^ dS β * (X⁻¹ ^ hS β * X ^ hS β) := by ring
            _ = _ := by rw [this, mul_one]
      _ = _ := by
          rw [ENNReal.tsum_mul_left]
          congr 1
          exact tsum_pow_lin X fun j => ((j : ℕ) + 1) * p ^ ((j : ℕ) + 2)
  -- the partition function
  have hZ : Zs p (k + 1) T = (1 - X ^ p)⁻¹ * ∏ j : Fin k, (1 - X ^ (((j : ℕ) + 2) * p ^ ((j : ℕ) + 2)))⁻¹ := by
    rw [Zs, ← hXdef, hsplit]
    simp_rw [wt_cons, pow_add X]
    simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    rw [show ∑' a : ℕ, X ^ (p * a) = (1 - X ^ p)⁻¹ by simp_rw [pow_mul]; exact ENNReal.tsum_geometric _]
    congr 1
    rw [← tsum_pow_lin X fun j => ((j : ℕ) + 2) * p ^ ((j : ℕ) + 2)]
    congr 1; funext β
    rw [← pow_add]; congr 1
    simp only [hS, dS, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- the ratio
  have hR : ∏ j : Fin k, (1 - X ^ (((j : ℕ) + 1) * p ^ ((j : ℕ) + 2)))⁻¹ ≤
      (k + 1 : ℕ) * ∏ j : Fin k, (1 - X ^ (((j : ℕ) + 2) * p ^ ((j : ℕ) + 2)))⁻¹ := by
    rw [← prod_ratio k, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod' fun j _ => ?_
    have hy := xT_pow (p := p) (m := k + 1) (T := T) (p ^ ((j : ℕ) + 2))
    set y := Real.exp (-(p ^ ((j : ℕ) + 2) : ℕ) / (T * p ^ (k + 1)))
    have hy1 : y < 1 := by
      rw [← Real.exp_zero]; refine Real.exp_lt_exp.2 ?_
      have : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      rw [neg_div]; exact neg_lt_zero.2 (by positivity)
    rw [mul_comm ((j : ℕ) + 1), mul_comm ((j : ℕ) + 2), pow_mul, pow_mul,
      show X ^ p ^ ((j : ℕ) + 2) = ENNReal.ofReal y from hy]
    have := ratio_le (y := y) (Real.exp_pos _).le hy1 (k := (j : ℕ) + 1) (by omega)
    push_cast at this ⊢
    convert this using 4
  calc _ ≤ _ := hL
    _ ≤ X ^ g * (1 - X ^ p)⁻¹ * ((k + 1 : ℕ) * ∏ j : Fin k, (1 - X ^ (((j : ℕ) + 2) * p ^ ((j : ℕ) + 2)))⁻¹) := by
        gcongr
    _ = _ := by rw [hZ]; ring

/-! ## The tail sum: chart conditions plus the point remainder -/

/-- The tail bound `E` of the count, as in the release's statement of the count. -/
def expLog (m D i : ℕ) (T : ℝ) : ℝ :=
  m * Real.exp (-D / T) * (-T * Real.log (1 - Real.exp (-i / T)) + T / i)

/-- `(1 − e^(−u))⁻¹ ≤ 1 + 1/u`. -/
theorem inv_one_sub_exp_le {u : ℝ} (hu : 0 < u) : (1 - Real.exp (-u))⁻¹ ≤ 1 + 1 / u := by
  have h1 : Real.exp (-u) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have h2 : (1 + u) * Real.exp (-u) ≤ 1 := by
    have := Real.add_one_le_exp u
    have he : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-u)]
  rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
  field_simp
  nlinarith

/-- `y/(1 − y) ≤ T/i` for `y = e^(−i/T)`. -/
theorem geom_le {i : ℝ} (hi : 0 < i) (hT : 0 < T) :
    Real.exp (-i / T) / (1 - Real.exp (-i / T)) ≤ T / i := by
  have hu : 0 < i / T := div_pos hi hT
  have h1 : Real.exp (-i / T) < 1 := by
    rw [← Real.exp_zero, neg_div]; exact Real.exp_lt_exp.2 (by linarith)
  have h2 : (1 + i / T) * Real.exp (-i / T) ≤ 1 := by
    have := Real.add_one_le_exp (i / T)
    have he : Real.exp (i / T) * Real.exp (-i / T) = 1 := by
      rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-i / T)]
  rw [div_le_div_iff₀ (by linarith) hi]
  have : (1 + i / T) * T = T + i := by field_simp
  nlinarith [Real.exp_pos (-i / T)]

/-- **Tail sum.** All chart conditions (`e ≥ 2`) and the point remainder (`e = 1`):
`Σ_(e,s,α : D p^m + (e+1)(i p^m + s) < ht α) x^(wt α) ≤ p^m E · Z`. -/
theorem tailsum_le (hp : 2 ≤ p) (hT : 0 < T) (D i : ℕ) (hi : 1 ≤ i) :
    ∑' x : ℕ × ℕ × (Fin m → ℕ),
      (if D * p ^ m + (x.1 + 1) * (i * p ^ m + x.2.1) < ht p x.2.2 then xT p m T ^ wt p x.2.2 else 0) ≤
    ENNReal.ofReal (p ^ m * expLog m D i T) * Zs p m T := by
  set X := xT p m T with hXdef
  have hpm : (0 : ℝ) < (p : ℝ) ^ m := by have : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
                                         positivity
  have hpm1 : (1 : ℝ) ≤ (p : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
  rw [ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_prod']
  -- the tail lemma inside
  calc _ ≤ ∑' e : ℕ, ∑' s : ℕ, m * X ^ (D * p ^ m + (e + 1) * (i * p ^ m + s)) * Zs p m T := by
        gcongr with e s
        exact tail_le hp hT _
    _ = (m * X ^ (D * p ^ m) * ∑' e : ℕ, X ^ ((e + 1) * (i * p ^ m)) * (1 - X ^ (e + 1))⁻¹) * Zs p m T := by
        simp_rw [ENNReal.tsum_mul_right]
        congr 1
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun e => ?_
        rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun s => ?_
        rw [← pow_mul, mul_add, pow_add, pow_add]; ring
    _ ≤ ENNReal.ofReal (p ^ m * expLog m D i T) * Zs p m T := by
        gcongr
        set y := Real.exp (-(i : ℝ) / T) with hy
        have hy0 : 0 ≤ y := (Real.exp_pos _).le
        have hy1 : y < 1 := by
          rw [hy, ← Real.exp_zero, neg_div]
          exact Real.exp_lt_exp.2 (by have : (0 : ℝ) < i := by exact_mod_cast hi
                                      have := div_pos this hT; linarith)
        have hXe : ∀ e : ℕ, X ^ ((e + 1) * (i * p ^ m)) = ENNReal.ofReal (y ^ (e + 1)) := fun e => by
          rw [hXdef, xT_pow, hy, ← Real.exp_nat_mul]; congr 2; push_cast; field_simp
        have hXd : X ^ (D * p ^ m) = ENNReal.ofReal (Real.exp (-D / T)) := by
          rw [hXdef, xT_pow]; congr 2; push_cast; field_simp
        have hXi : ∀ e : ℕ, (1 - X ^ (e + 1))⁻¹ ≤ ENNReal.ofReal (1 + T * p ^ m / (e + 1)) := fun e => by
          have hu : (0 : ℝ) < (e + 1) / (T * p ^ m) := by positivity
          have h1 : Real.exp (-((e + 1) / (T * p ^ m))) < 1 := by
            have := Real.exp_lt_exp.2 (show -((e + 1) / (T * p ^ m)) < 0 by linarith)
            rwa [Real.exp_zero] at this
          rw [hXdef, xT_pow, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le,
            ← ENNReal.ofReal_inv_of_pos (by push_cast; rw [neg_div]; linarith)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := inv_one_sub_exp_le hu
          push_cast; rw [neg_div]
          convert this using 2; field_simp
        have hyabs : |y| < 1 := by rw [abs_of_nonneg hy0]; exact hy1
        have hs1 : Summable fun e : ℕ => y ^ (e + 1) :=
          (summable_geometric_of_lt_one hy0 hy1).comp_injective (add_left_injective 1)
        have hs2 := (Real.hasSum_pow_div_log_of_abs_lt_one hyabs)
        let f : ℕ → ℝ := fun e => y ^ (e + 1) + T * p ^ m * (y ^ (e + 1) / (e + 1))
        have hf0 : ∀ e, 0 ≤ f e := fun e => by positivity
        have hfs : HasSum f (y / (1 - y) + T * p ^ m * -Real.log (1 - y)) := by
          refine HasSum.add ?_ (hs2.mul_left _)
          have := (hasSum_geometric_of_lt_one hy0 hy1).mul_left y
          convert this using 1
          · funext e; ring
          · field_simp
        calc (m : ℝ≥0∞) * X ^ (D * p ^ m) * ∑' e : ℕ, X ^ ((e + 1) * (i * p ^ m)) * (1 - X ^ (e + 1))⁻¹
            ≤ (m : ℝ≥0∞) * X ^ (D * p ^ m) * ∑' e : ℕ, ENNReal.ofReal (f e) := by
              gcongr with e
              rw [hXe]
              calc ENNReal.ofReal (y ^ (e + 1)) * (1 - X ^ (e + 1))⁻¹
                  ≤ ENNReal.ofReal (y ^ (e + 1)) * ENNReal.ofReal (1 + T * p ^ m / (e + 1)) := by
                    gcongr; exact hXi e
                _ = ENNReal.ofReal (f e) := by
                    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; simp only [f]; ring
          _ = ENNReal.ofReal (m * Real.exp (-D / T) * (y / (1 - y) + T * p ^ m * -Real.log (1 - y))) := by
              rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hfs.summable, hfs.tsum_eq, hXd,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
          _ ≤ _ := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hg := geom_le (i := (i : ℝ)) (by exact_mod_cast hi) hT
              rw [← hy] at hg
              have hL : 0 ≤ -Real.log (1 - y) := by
                rw [neg_nonneg]; exact Real.log_nonpos (by linarith) (by linarith)
              have hme : 0 ≤ (m : ℝ) * Real.exp (-D / T) := by positivity
              have hTi : 0 ≤ T / i := by positivity
              rw [expLog, ← hy]
              have : y / (1 - y) + T * p ^ m * -Real.log (1 - y) ≤
                  p ^ m * (-T * Real.log (1 - y) + T / i) := by nlinarith
              nlinarith

/-! ## The count -/

/-- Counting a down-set of `ℕ`. -/
theorem tsum_count (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (hP : ∀ c, P c ↔ c < n) (a : ℝ≥0∞) :
    ∑' c : ℕ, (if P c then a else 0) = n * a := by
  rw [tsum_eq_sum (s := Finset.range n) fun c hc => if_neg (by rw [hP]; simpa using hc)]
  rw [Finset.sum_congr rfl fun c hc => if_pos ((hP c).2 (Finset.mem_range.1 hc))]
  simp

/-- Reordering a sum over `ℕ × A × B`. -/
theorem tsum_triple {A B : Type*} (F : ℕ × A × B → ℝ≥0∞) :
    ∑' x, F x = ∑' a : A, ∑' b : B, ∑' c : ℕ, F (c, a, b) := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm, ENNReal.tsum_prod']

/-- Point conditions, one tail at a time: `Σ_α (M ∸ h) w + μZ = MZ + Σ_(k, α : M + k < h) w`. -/
theorem point_identity (hp : 2 ≤ p) (hT : 0 < T) (M : ℕ) :
    ∑' α : Fin m → ℕ, ((M - ht p α : ℕ) : ℝ≥0∞) * xT p m T ^ wt p α + ENNReal.ofReal (mu p m T) * Zs p m T =
      M * Zs p m T + ∑' k : ℕ, ∑' α : Fin m → ℕ, (if M + k < ht p α then xT p m T ^ wt p α else 0) := by
  classical
  rw [← tsum_ht hp hT, ← ENNReal.tsum_add, Zs, ← ENNReal.tsum_mul_left, ENNReal.tsum_comm, ← ENNReal.tsum_add]
  refine tsum_congr fun α => ?_
  rw [← add_mul]
  rw [show (fun k : ℕ => if M + k < ht p α then xT p m T ^ wt p α else 0) =
    fun k => (if M + k < ht p α then (1 : ℝ≥0∞) else 0) * xT p m T ^ wt p α from
      funext fun k => by split_ifs <;> simp]
  rw [ENNReal.tsum_mul_right, ← add_mul]
  congr 1
  rw [tsum_count (ht p α - M) _ (fun k => by omega), mul_one]
  norm_cast
  omega

/-- Unknowns, one pair of tails at a time. -/
theorem place_bound (n h : ℕ) : (n + 1 : ℝ≥0∞) ≤ ((n + 1 - h : ℕ) : ℝ≥0∞) + h := by
  norm_cast; omega

/-- **The count.** Under the release's width condition (`q(D+i) + qE ≤ N + (q−2)(T H_m − 2)`), `q` times the
weighted number of point and chart conditions is smaller than the weighted number of unknowns. -/
theorem expLog_nonneg {D i : ℕ} (hT : 0 < T) (hi : 1 ≤ i) : 0 ≤ expLog m D i T := by
  have hy1 : Real.exp (-(i : ℝ) / T) < 1 := by
    have := Real.exp_lt_exp.2 (show -(i : ℝ) / T < 0 by
      rw [neg_div]; exact neg_lt_zero.2 (div_pos (by exact_mod_cast hi) hT))
    rwa [Real.exp_zero] at this
  have hL : Real.log (1 - Real.exp (-(i : ℝ) / T)) ≤ 0 :=
    Real.log_nonpos (by linarith [Real.exp_pos (-(i : ℝ) / T)]) (by linarith [Real.exp_pos (-(i : ℝ) / T)])
  unfold expLog
  have : 0 ≤ -T * Real.log (1 - Real.exp (-(i : ℝ) / T)) := by nlinarith
  positivity

theorem count_lt {q D i N : ℕ} (hq : 2 ≤ q) (hp : 2 ≤ p) (hT : 0 < T) (hi : 1 ≤ i)
    (hpar : q * (D + i : ℝ) + q * expLog m D i T ≤ N + (q - 2 : ℝ) * (T * (harmonic m : ℝ) - 2)) :
    q * (∑' x : ℕ × (Fin m → ℕ) × (Fin m → ℕ),
          (if x.1 + ht p x.2.1 < (D + i) * p ^ m then xT p m T ^ (wt p x.2.1 + wt p x.2.2) else 0) +
        ∑' x : (ℕ × ℕ) × (Fin m → ℕ) × (Fin m → ℕ),
          (if D * p ^ m + (x.1.1 + 2) * (i * p ^ m + x.1.2) < ht p x.2.1 then
            xT p m T ^ (wt p x.2.1 + wt p x.2.2) else 0)) <
      ∑' x : ℕ × (Fin m → ℕ) × (Fin m → ℕ),
        (if x.1 + ht p x.2.1 + ht p x.2.2 ≤ N * p ^ m then xT p m T ^ (wt p x.2.1 + wt p x.2.2) else 0) := by
  classical
  set X := xT p m T with hXdef
  set Z := Zs p m T with hZdef
  set M := (D + i) * p ^ m with hM
  have hZ0 : Z ≠ 0 := Zs_ne_zero hp hT
  have hZt : Z ≠ ⊤ := Zs_ne_top hp hT
  -- point conditions
  set SP := ∑' α : Fin m → ℕ, ((M - ht p α : ℕ) : ℝ≥0∞) * X ^ wt p α with hSP
  have hpt : ∑' x : ℕ × (Fin m → ℕ) × (Fin m → ℕ),
      (if x.1 + ht p x.2.1 < M then X ^ (wt p x.2.1 + wt p x.2.2) else 0) = SP * Z := by
    rw [tsum_triple, hSP, hZdef, Zs, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun b => ?_
    dsimp only
    rw [tsum_count (M - ht p a) _ (fun c => by omega), pow_add, mul_assoc]
  -- chart conditions
  set SC := ∑' e : ℕ, ∑' s : ℕ, ∑' α : Fin m → ℕ,
    (if D * p ^ m + (e + 2) * (i * p ^ m + s) < ht p α then X ^ wt p α else 0) with hSC
  have hch : ∑' x : (ℕ × ℕ) × (Fin m → ℕ) × (Fin m → ℕ),
      (if D * p ^ m + (x.1.1 + 2) * (i * p ^ m + x.1.2) < ht p x.2.1 then
        X ^ (wt p x.2.1 + wt p x.2.2) else 0) = SC * Z := by
    rw [ENNReal.tsum_prod', ENNReal.tsum_prod', hSC, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun e => ?_
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun s => ?_
    rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [hZdef, Zs, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun b => ?_
    split_ifs <;> simp [pow_add, hXdef]
  -- the remainder plus the charts is the tail sum
  set R := ∑' k : ℕ, ∑' α : Fin m → ℕ, (if M + k < ht p α then X ^ wt p α else 0) with hR
  have hRC : R + SC ≤ ENNReal.ofReal (p ^ m * expLog m D i T) * Z := by
    refine le_trans (le_of_eq ?_) (tailsum_le hp hT D i hi)
    rw [ENNReal.tsum_prod', tsum_eq_zero_add' ENNReal.summable]
    congr 1
    · rw [ENNReal.tsum_prod', hR]
      refine tsum_congr fun k => tsum_congr fun α => ?_
      rw [show M + k = D * p ^ m + (0 + 1) * (i * p ^ m + k) by rw [hM]; ring]
    · refine tsum_congr fun e => ?_
      rw [ENNReal.tsum_prod']
  -- unknowns
  set U := ∑' x : ℕ × (Fin m → ℕ) × (Fin m → ℕ),
    (if x.1 + ht p x.2.1 + ht p x.2.2 ≤ N * p ^ m then X ^ (wt p x.2.1 + wt p x.2.2) else 0) with hUdef
  have hU : U = ∑' a : Fin m → ℕ, ∑' b : Fin m → ℕ,
      ((N * p ^ m + 1 - (ht p a + ht p b) : ℕ) : ℝ≥0∞) * (X ^ wt p a * X ^ wt p b) := by
    rw [hUdef, tsum_triple]
    refine tsum_congr fun a => tsum_congr fun b => ?_
    dsimp only
    rw [tsum_count (N * p ^ m + 1 - (ht p a + ht p b)) _ (fun c => by omega), pow_add]
  have hH : ∑' a : Fin m → ℕ, ∑' b : Fin m → ℕ, ((ht p a + ht p b : ℕ) : ℝ≥0∞) * (X ^ wt p a * X ^ wt p b) =
      2 * (ENNReal.ofReal (mu p m T) * Z) * Z := by
    have h1 := tsum_ht (m := m) hp hT
    simp_rw [Nat.cast_add, add_mul, ENNReal.tsum_add]
    have e1 : ∑' a : Fin m → ℕ, ∑' b : Fin m → ℕ, (ht p a : ℝ≥0∞) * (X ^ wt p a * X ^ wt p b) =
        ENNReal.ofReal (mu p m T) * Z * Z := by
      rw [← h1, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun a => ?_
      rw [hZdef, Zs, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun b => by rw [hXdef]; ring
    have e2 : ∑' a : Fin m → ℕ, ∑' b : Fin m → ℕ, (ht p b : ℝ≥0∞) * (X ^ wt p a * X ^ wt p b) =
        Z * (ENNReal.ofReal (mu p m T) * Z) := by
      rw [← h1, hZdef, Zs, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun a => ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun b => by rw [hXdef]; ring
    rw [e1, e2]; ring
  have hUlow : ((N * p ^ m + 1 : ℕ) : ℝ≥0∞) * Z * Z ≤ U + 2 * (ENNReal.ofReal (mu p m T) * Z) * Z := by
    have hc : ((N * p ^ m + 1 : ℕ) : ℝ≥0∞) * Z * Z = ∑' a : Fin m → ℕ, ∑' b : Fin m → ℕ,
        ((N * p ^ m + 1 : ℕ) : ℝ≥0∞) * (X ^ wt p a * X ^ wt p b) := by
      rw [hZdef, Zs, ← hXdef, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun a => ?_
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun b => by ring
    rw [hc, ← hH, hU, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun a => ?_
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun b => ?_
    rw [← add_mul]
    gcongr ?_ * _
    norm_cast; omega
  have hUpos : 0 < U := by
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum ((0 : ℕ), (0 : Fin m → ℕ), (0 : Fin m → ℕ)))
    have h0 : ∀ m : ℕ, ht p (0 : Fin m → ℕ) = 0 ∧ wt p (0 : Fin m → ℕ) = 0 := fun m => by simp [ht, wt]
    simp only [(h0 m).1, (h0 m).2, add_zero, zero_le, if_true, pow_zero, zero_lt_one]
  -- real bookkeeping
  set Zr := Z.toReal with hZr
  have hZr0 : 0 < Zr := ENNReal.toReal_pos hZ0 hZt
  have hZeq : Z = ENNReal.ofReal Zr := (ENNReal.ofReal_toReal hZt).symm
  set μ := mu p m T with hμ
  have hμ0 : 0 ≤ μ := mu_nonneg hp hT
  have hμge : (p : ℝ) ^ m * (T * (harmonic m : ℝ) - 2) ≤ μ := mu_ge hp hT
  set E := expLog m D i T with hE
  have hE0 : 0 ≤ E := expLog_nonneg hT hi
  have hpm : (0 : ℝ) ≤ (p : ℝ) ^ m := by positivity
  set a : ℝ := (M : ℝ) + p ^ m * E with ha
  -- conditions
  have hcond : SP + SC + ENNReal.ofReal (μ * Zr) ≤ ENNReal.ofReal (a * Zr) := by
    have h1 := point_identity (m := m) hp hT M
    rw [← hμ, ← hZdef] at h1
    calc SP + SC + ENNReal.ofReal (μ * Zr) = (SP + ENNReal.ofReal μ * Z) + SC := by
          rw [hZeq, ENNReal.ofReal_mul hμ0]; ring
      _ = M * Z + (R + SC) := by rw [h1]; ring
      _ ≤ M * Z + ENNReal.ofReal (p ^ m * E) * Z := by gcongr
      _ = ENNReal.ofReal (a * Zr) := by
          rw [ha, hZeq, add_mul, ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            ENNReal.ofReal_mul (show (0 : ℝ) ≤ p ^ m * E by positivity)]
  have hSPC : SP + SC ≤ ENNReal.ofReal ((a - μ) * Zr) := by
    rw [sub_mul, ENNReal.ofReal_sub _ (by positivity)]
    exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hcond
  set L : ℝ := Zr * (q * ((a - μ) * Zr)) with hL
  have hLHS : (q : ℝ≥0∞) * (SP * Z + SC * Z) ≤ ENNReal.ofReal L := by
    rw [← add_mul]
    calc (q : ℝ≥0∞) * ((SP + SC) * Z) ≤ q * (ENNReal.ofReal ((a - μ) * Zr) * Z) := by gcongr
      _ = ENNReal.ofReal L := by
          rw [hL, hZeq, ENNReal.ofReal_mul hZr0.le, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ q),
            ENNReal.ofReal_natCast]
          ring
  set Rr : ℝ := ((N * p ^ m + 1 : ℕ) : ℝ) * Zr * Zr - 2 * (μ * Zr) * Zr with hRr
  have hRU : ENNReal.ofReal Rr ≤ U := by
    rw [hRr, ENNReal.ofReal_sub _ (by positivity)]
    refine tsub_le_iff_right.2 ?_
    convert hUlow using 2
    · rw [hZeq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    · rw [hZeq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul hμ0, ENNReal.ofReal_ofNat]
  have hreal : L < Rr := by
    have h1 := mul_le_mul_of_nonneg_right hpar hpm
    have h2 := mul_le_mul_of_nonneg_left hμge (by linarith [show (2 : ℝ) ≤ q by exact_mod_cast hq] :
      (0 : ℝ) ≤ q - 2)
    have hkey : (q : ℝ) * (a - μ) < ((N * p ^ m + 1 : ℕ) : ℝ) - 2 * μ := by
      rw [ha, hM]; push_cast; nlinarith
    have hZ2 : 0 < Zr * Zr := mul_pos hZr0 hZr0
    rw [hL, hRr]
    nlinarith
  rw [hpt, hch]
  refine lt_of_le_of_lt hLHS ?_
  by_cases hR0 : Rr ≤ 0
  · rw [ENNReal.ofReal_of_nonpos (by linarith)]; exact hUpos
  · exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hreal) hRU

end OwnAbc.Step5A
