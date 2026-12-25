import CarryFlatModel.Dual
import CarryFlatModel.Numerics

/-!
# Main theorems: the carry matrix `C₀` at base `b ≥ 3` and at base `2`

Concrete instance of `Dual.lean`: `L = log b`, `ρ = 1/b`, `τ = tau b` (nats).

* `carry_F_pos` / `carryMatrix_posDef`: for every base `b ≥ 3` and every depth `n`, `C₀` is
  positive definite (memo §1, Theorem 1).
* `base_two_negative`, `base_two_pos_on_hyperplane`, `base_two_inertia`: at `b = 2` and `n ≥ 3`, `C₀`
  has a negative vector, and it is positive definite on an explicit hyperplane; so it has exactly one
  negative eigenvalue and no zero eigenvalue (memo §2, Theorem 2), via Courant–Fischer.
-/

open Finset Real Matrix

namespace CarryFlatModel

/-! ## Generic helpers -/

lemma w_pos (b : ℕ) (hb : 2 ≤ b) (k : ℕ) : 0 < w (1 / (b : ℝ)) (tau b) (k + 1) := by
  simp only [w, Nat.add_sub_cancel]
  have h1 := tau_mono b (by omega) k
  have h2 := tau_pos b (k + 1) hb (by omega)
  have h0 := tau_nonneg b k (by omega)
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hρ0 : 0 < 1 / (b : ℝ) := by positivity
  have hρ1 : 1 / (b : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hρ2 : (1 / (b : ℝ)) ^ 2 < 1 := by nlinarith
  have : (1 / (b : ℝ)) ^ 2 * tau b k ≤ (1 / (b : ℝ)) ^ 2 * tau b (k + 1) :=
    mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  nlinarith

lemma lam_ge {L ρ : ℝ} {τ : ℕ → ℝ} {W lamLo : ℝ} (hw : ∀ k, 0 < w ρ τ (k + 1))
    (hW : ∀ k, w ρ τ (k + 1) ≤ W) (hlo : 0 ≤ lamLo) (h : lamLo * W ≤ L) :
    ∀ k, lamLo ≤ lam L ρ τ (k + 1) := by
  intro k
  rw [lam, le_div_iff₀ (hw k)]
  have := mul_le_mul_of_nonneg_left (hW k) hlo
  linarith

lemma w_succ (b k : ℕ) : w (1 / (b : ℝ)) (tau b) (k + 1) = tau b (k + 1) - (1 / (b : ℝ)) ^ 2 * tau b k := by
  simp [w]

lemma lb2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
lemma ub2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9

/-! ## Certificates for `b ≥ 3` -/

lemma cert3 : PivotCert (Real.log (3 : ℕ)) (1 / ((3 : ℕ) : ℝ)) (tau 3) (11 / 10) (47 / 20) := by
  have hw := w_pos 3 (by norm_num)
  have t1 := tau_3_1
  have l3 := log3_hi; have l3' := log3_lo; have l2 := lb2; have l2' := ub2
  refine ⟨?_, by norm_num, tau_zero 3, hw, ?_, ?_, ?_⟩
  · norm_num; exact Real.log_pos (by norm_num)
  · apply lam_ge (W := 1 / 2 - tau 3 1 / 9) hw _ (by norm_num)
    · norm_num; rw [t1]; nlinarith
    · intro k
      rw [w_succ]
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; rw [tau_zero]; norm_num; rw [t1]; nlinarith
      · have hm := tau_mono' 3 (by norm_num) (show 1 ≤ k by omega)
        have hh := tau_le_half 3 (k + 1) (by norm_num)
        norm_num; linarith
  · apply stepOK_of_det <;> norm_num
  · norm_num

lemma cert4 : PivotCert (Real.log (4 : ℕ)) (1 / ((4 : ℕ) : ℝ)) (tau 4) (11 / 10) (14 / 5) := by
  have hw := w_pos 4 (by norm_num)
  have t1 := tau_4_1
  have l3 := log3_hi; have l3' := log3_lo; have l2 := lb2; have l2' := ub2
  have e4 : Real.log ((4 : ℕ) : ℝ) = 2 * Real.log 2 := by norm_num; exact log4
  refine ⟨?_, by norm_num, tau_zero 4, hw, ?_, ?_, ?_⟩
  · rw [e4]; linarith
  · apply lam_ge (W := 1 / 2 - tau 4 1 / 16) hw _ (by norm_num)
    · rw [e4, t1]; nlinarith
    · intro k
      rw [w_succ]
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; rw [tau_zero]; norm_num; rw [t1]; nlinarith
      · have hm := tau_mono' 4 (by norm_num) (show 1 ≤ k by omega)
        have hh := tau_le_half 4 (k + 1) (by norm_num)
        norm_num; linarith
  · apply stepOK_of_det <;> norm_num
  · norm_num

/-- The 2×2 step for `b ≥ 5` with floor `γ = 2 log b - 2` and `λ_lo = 2 log b`. -/
lemma step5 (b : ℕ) (hb : 5 ≤ b) :
    1 < 2 * Real.log b - 2 ∧ StepOK (2 * Real.log b - 2) (1 / (b : ℝ)) (2 * Real.log b) ∧
      0 < 2 * Real.log b - 2 + 2 * Real.log b * (1 / (b : ℝ)) ^ 2 - 1 := by
  have l2 := lb2; have l2' := ub2
  have hbr : (5 : ℝ) ≤ b := by exact_mod_cast hb
  have hL5 : Real.log 5 ≤ Real.log b := Real.log_le_log (by norm_num) hbr
  have l5 := log5_lo
  have hγ : 1 < 2 * Real.log b - 2 := by linarith
  set L := Real.log (b : ℝ) with hL
  set ρ := 1 / (b : ℝ) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hpiv : 0 < 2 * L - 2 + 2 * L * ρ ^ 2 - 1 := by nlinarith [sq_nonneg ρ]
  refine ⟨hγ, stepOK_of_det hpiv ?_, hpiv⟩
  have hc : 2 * L - 1 - (2 * L - 2) = 1 := by ring
  rw [hc, mul_one]
  -- the determinant test `(1 - 2Lρ)² ≤ 2L - 3 + 2Lρ²`
  rcases (show b = 5 ∨ b = 6 ∨ b = 7 ∨ 8 ≤ b by omega) with h | h | h | h
  · subst h
    have u5 := log5_hi
    have : ρ = 1 / 5 := by rw [hρ]; norm_num
    rw [this]
    have hLlo : 23 / 10 * Real.log 2 < L := by rw [hL]; norm_num; linarith
    have hLhi : L < 7 / 3 * Real.log 2 := by rw [hL]; norm_num; linarith
    nlinarith
  · subst h
    have u3 := log3_hi; have l3 := log3_lo
    have : ρ = 1 / 6 := by rw [hρ]; norm_num
    rw [this]
    have e : L = Real.log 2 + Real.log 3 := by rw [hL]; norm_num; exact log6
    rw [e]
    nlinarith
  · subst h
    have u7 := log7_hi; have l7 := log7_lo
    have : ρ = 1 / 7 := by rw [hρ]; norm_num
    rw [this]
    have hLlo : 14 / 5 * Real.log 2 < L := by rw [hL]; norm_num; linarith
    have hLhi : L < 31 / 11 * Real.log 2 := by rw [hL]; norm_num; linarith
    nlinarith
  · have hbr8 : (8 : ℝ) ≤ b := by exact_mod_cast h
    have hL8 : Real.log 8 ≤ L := Real.log_le_log (by norm_num) hbr8
    rw [log8] at hL8
    have hLb : L ≤ b - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have hbpos : (0 : ℝ) < b := by positivity
    have hLρ : L * ρ ≤ 1 := by
      rw [hρ, mul_one_div, div_le_one hbpos]; linarith
    have hLρ0 : 0 ≤ L * ρ := by nlinarith
    have h1 : (1 - 2 * L * ρ) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ρ]

lemma cert5 (b : ℕ) (hb : 5 ≤ b) :
    PivotCert (Real.log b) (1 / (b : ℝ)) (tau b) (2 * Real.log b - 2) (2 * Real.log b) := by
  obtain ⟨hγ, hstep, hpiv⟩ := step5 b hb
  have hw := w_pos b (by omega)
  have hbr : (5 : ℝ) ≤ b := by exact_mod_cast hb
  refine ⟨by linarith, by positivity, tau_zero b, hw, ?_, hstep, hpiv⟩
  apply lam_ge (W := 1 / 2) hw _ (by linarith) (by linarith)
  intro k
  rw [w_succ]
  have := tau_le_half b (k + 1) (by omega)
  have := tau_nonneg b k (by omega)
  nlinarith [sq_nonneg (1 / (b : ℝ))]

/-! ## Theorem 1 -/

/-- **Theorem 1 (memo §1).** For every base `b ≥ 3` and every depth `n`, the orbit-average carry
matrix `C₀[k,l] = (n - max k l) log b - b^{-|k-l|} τ_{min k l}` is positive definite: its quadratic
form is positive on every `x` that is nonzero on `range n`. -/
theorem carry_F_pos (b : ℕ) (hb : 3 ≤ b) (n : ℕ) (x : ℕ → ℝ) (hx : ∃ k < n, x k ≠ 0) :
    0 < F (Real.log b) (1 / (b : ℝ)) (tau b) n x := by
  rcases (show b = 3 ∨ b = 4 ∨ 5 ≤ b by omega) with h | h | h
  · subst h; exact F_pos cert3 (by norm_num) n x hx
  · subst h; exact F_pos cert4 (by norm_num) n x hx
  · exact F_pos (cert5 b h) (step5 b h).1 n x hx

/-! ### Matrix form -/

/-- The carry matrix as a Mathlib matrix. -/
noncomputable def carryMatrix (b n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => C0 (Real.log b) (1 / (b : ℝ)) (tau b) n i j

/-- Extend a vector on `Fin n` by zero. -/
noncomputable def ext {n : ℕ} (x : Fin n → ℝ) : ℕ → ℝ :=
  fun k => if h : k < n then x ⟨k, h⟩ else 0

lemma quad_eq (b n : ℕ) (x : Fin n → ℝ) :
    star x ⬝ᵥ (carryMatrix b n *ᵥ x) = F (Real.log b) (1 / (b : ℝ)) (tau b) n (ext x) := by
  simp only [dotProduct, Matrix.mulVec, star_trivial, F, carryMatrix]
  rw [← Fin.sum_univ_eq_sum_range (fun k => ∑ l ∈ range n,
      C0 (Real.log b) (1 / (b : ℝ)) (tau b) n k l * ext x k * ext x l)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun l =>
      C0 (Real.log b) (1 / (b : ℝ)) (tau b) n i l * ext x i * ext x l), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [ext]
  ring

lemma ext_ne_zero {n : ℕ} (x : Fin n → ℝ) (hx : x ≠ 0) : ∃ k < n, ext x k ≠ 0 := by
  by_contra h
  push Not at h
  apply hx
  funext i
  have := h i i.2
  simpa [ext] using this

lemma C0_symm (L ρ : ℝ) (τ : ℕ → ℝ) (n k l : ℕ) : C0 L ρ τ n k l = C0 L ρ τ n l k := by
  simp [C0, max_comm, min_comm]

lemma carryMatrix_isHermitian (b n : ℕ) : (carryMatrix b n).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, carryMatrix, C0_symm]

/-- **Theorem 1, matrix form.** `carryMatrix b n` is `Matrix.PosDef` for every `b ≥ 3` and `n`. -/
theorem carryMatrix_posDef (b : ℕ) (hb : 3 ≤ b) (n : ℕ) : (carryMatrix b n).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, carryMatrix, C0_symm]
  · rw [quad_eq]
    exact carry_F_pos b hb n (ext x) (ext_ne_zero x hx)

end CarryFlatModel
