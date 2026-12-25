import CarryFlatModel.Main
import CarryFlatModel.Inertia

/-!
# Base 2: exactly one negative direction from mod 8 on (memo §2)

* `cert2`: a pivot certificate with floor `γ = 0.7 < 1` and `λ_lo = 1.79`. By the abstract
  theorem B this makes `C₀` positive on the hyperplane `c_{n-1}(x) = 0` at every depth.
* `F_two_point`: on `x = e_{n-1} - ½ e_{n-2}` the form equals `log 2 / 2 - w_{n-1}`, and
  `w_k > log 2 / 2` for every `k ≥ 2` (uses `τ₂`, `τ₃` exactly and `τ ≤ ½`), so it is negative.

The memo's upper induction (`ψ_k ≤ 0.95`) is not needed: an explicit negative vector replaces it.
-/

open Finset Real Matrix

namespace CarryFlatModel

lemma cert2 : PivotCert (Real.log (2 : ℕ)) (1 / ((2 : ℕ) : ℝ)) (tau 2) (7 / 10) (179 / 100) := by
  have hw := w_pos 2 le_rfl
  have t1 := tau_2_1; have t2 := tau_2_2
  have l3 := log3_hi; have l3' := log3_lo; have l2 := lb2; have l2' := ub2
  refine ⟨?_, by norm_num, tau_zero 2, hw, ?_, ?_, ?_⟩
  · norm_num; exact Real.log_pos (by norm_num)
  · apply lam_ge (W := 1 / 2 - tau 2 2 / 4) hw _ (by norm_num)
    · norm_num; rw [t2]; nlinarith
    · intro k
      rw [w_succ]
      rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with hk | hk | hk
      · subst hk; rw [tau_zero, t1, t2]; norm_num; nlinarith
      · subst hk; rw [t1, t2]; norm_num; nlinarith
      · have hm := tau_mono' 2 (by norm_num) hk
        have hh := tau_le_half 2 (k + 1) (by norm_num)
        norm_num; linarith
  · apply stepOK_of_det <;> norm_num
  · norm_num

/-- `w_k > log 2 / 2` at base 2 for every `k ≥ 2`. -/
lemma w2_gt (k : ℕ) : Real.log 2 / 2 < w (1 / ((2 : ℕ) : ℝ)) (tau 2) (k + 2) := by
  have t1 := tau_2_1; have t2 := tau_2_2; have t3 := tau_2_3
  have l3 := log3_hi; have l5 := log5_hi; have l7 := log7_hi; have l2 := lb2; have l2' := ub2
  rw [show k + 2 = (k + 1) + 1 by ring, w_succ]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; rw [t1, t2]; norm_num; nlinarith
  · have hm := tau_mono' 2 (by norm_num) (show 3 ≤ k + 2 by omega)
    have hh := tau_le_half 2 (k + 1) (by norm_num)
    rw [t3] at hm
    norm_num
    nlinarith

/-- The two-point test vector `e_{m+2} - ½ e_{m+1}`. -/
noncomputable def xneg (m : ℕ) : ℕ → ℝ := fun k => if k = m + 2 then 1 else if k = m + 1 then -1 / 2 else 0

lemma sum_xneg (m : ℕ) (g : ℕ → ℝ) :
    ∑ l ∈ range (m + 3), g l * xneg m l = g (m + 2) - g (m + 1) / 2 := by
  rw [show m + 3 = (m + 1) + 1 + 1 by ring, sum_range_succ, sum_range_succ]
  have h0 : ∑ l ∈ range (m + 1), g l * xneg m l = 0 :=
    Finset.sum_eq_zero fun l hl => by
      have := mem_range.1 hl
      simp [xneg, show l ≠ m + 2 by omega, show l ≠ m + 1 by omega]
  rw [h0]
  simp [xneg]
  ring

lemma F_two_point (L ρ : ℝ) (τ : ℕ → ℝ) (m : ℕ) :
    F L ρ τ (m + 3) (xneg m) =
      (L - τ (m + 2)) - (L - ρ * τ (m + 1)) / 2 - ((L - ρ * τ (m + 1)) - (2 * L - τ (m + 1)) / 2) / 2 := by
  rw [F]
  have hin : ∀ k, ∑ l ∈ range (m + 3), C0 L ρ τ (m + 3) k l * xneg m k * xneg m l
      = (C0 L ρ τ (m + 3) k (m + 2) - C0 L ρ τ (m + 3) k (m + 1) / 2) * xneg m k := by
    intro k
    rw [sum_xneg m (fun l => C0 L ρ τ (m + 3) k l * xneg m k)]
    ring
  rw [Finset.sum_congr rfl (fun k _ => hin k),
    sum_xneg m (fun k => C0 L ρ τ (m + 3) k (m + 2) - C0 L ρ τ (m + 3) k (m + 1) / 2)]
  simp only [C0]
  have e1 : max (m + 2) (m + 2) = m + 2 := max_self _
  have e2 : max (m + 2) (m + 1) = m + 2 := by omega
  have e3 : max (m + 1) (m + 2) = m + 2 := by omega
  have e4 : max (m + 1) (m + 1) = m + 1 := max_self _
  have f1 : min (m + 2) (m + 2) = m + 2 := min_self _
  have f2 : min (m + 2) (m + 1) = m + 1 := by omega
  have f3 : min (m + 1) (m + 2) = m + 1 := by omega
  have f4 : min (m + 1) (m + 1) = m + 1 := min_self _
  rw [e1, e2, e3, e4, f1, f2, f3, f4]
  have g1 : m + 2 - (m + 2) = 0 := by omega
  have g2 : m + 2 - (m + 1) = 1 := by omega
  have g3 : m + 1 - (m + 1) = 0 := by omega
  rw [g1, g2, g3]
  push_cast
  ring

/-- **Theorem 2a.** At base 2, for every depth `n ≥ 3`, `C₀` has a negative vector. -/
theorem base_two_negative (m : ℕ) :
    F (Real.log (2 : ℕ)) (1 / ((2 : ℕ) : ℝ)) (tau 2) (m + 3) (xneg m) < 0 := by
  rw [F_two_point]
  have := w2_gt m
  rw [show m + 2 = (m + 1) + 1 by ring, w_succ] at this
  norm_num at this ⊢
  linarith

/-- The hyperplane functional `x ↦ c_m(x)` has explicit coefficients. -/
noncomputable def gcoef (ρ : ℝ) (τ : ℕ → ℝ) (m k : ℕ) : ℝ :=
  ρ ^ m * ∑ i ∈ range m, (if i < k then a ρ τ i * ρ ^ k else 0)

lemma dualVec_last_eq (ρ : ℝ) (τ : ℕ → ℝ) (m : ℕ) (x : ℕ → ℝ) :
    dualVec ρ τ (m + 1) x m = ∑ k ∈ range (m + 1), gcoef ρ τ m k * x k := by
  rw [dualVec, if_pos (by omega), U]
  simp only [u, T, gcoef, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-- **Theorem 2b.** At base 2, for every depth `n = m + 1`, `C₀` is positive on every nonzero `x`
in the hyperplane `Σ_k gcoef_k x_k = 0`. -/
theorem base_two_pos_on_hyperplane (m : ℕ) (x : ℕ → ℝ) (hx : ∃ k < m + 1, x k ≠ 0)
    (hg : ∑ k ∈ range (m + 1), gcoef (1 / ((2 : ℕ) : ℝ)) (tau 2) m k * x k = 0) :
    0 < F (Real.log (2 : ℕ)) (1 / ((2 : ℕ) : ℝ)) (tau 2) (m + 1) x := by
  apply F_pos_on_hyperplane cert2 m x hx
  rw [dualVec_last_eq]; exact hg

/-! ### Matrix form -/

lemma F_congr (L ρ : ℝ) (τ : ℕ → ℝ) (n : ℕ) (x y : ℕ → ℝ) (h : ∀ k < n, x k = y k) :
    F L ρ τ n x = F L ρ τ n y := by
  simp only [F]
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => ?_
  rw [h k (mem_range.1 hk), h l (mem_range.1 hl)]

/-- **Theorem 2, matrix form.** For `n ≥ 3`, `carryMatrix 2 n` has a vector with negative value, and
there is a nonzero `g` such that it is positive definite on the hyperplane `g ⬝ᵥ x = 0`. By
Courant–Fischer this says: exactly one negative eigenvalue, the other `n - 1` positive
(see `base_two_eigenvalues` for the eigenvalue statement). -/
theorem base_two_inertia (n : ℕ) (hn : 3 ≤ n) :
    (∃ x : Fin n → ℝ, star x ⬝ᵥ (carryMatrix 2 n *ᵥ x) < 0) ∧
    (∃ g : Fin n → ℝ, g ≠ 0 ∧
      ∀ x : Fin n → ℝ, x ≠ 0 → g ⬝ᵥ x = 0 → 0 < star x ⬝ᵥ (carryMatrix 2 n *ᵥ x)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  -- negative vector
  set x0 : Fin (m + 3) → ℝ := fun i => xneg m i
  have hneg : star x0 ⬝ᵥ (carryMatrix 2 (m + 3) *ᵥ x0) < 0 := by
    rw [quad_eq, F_congr _ _ _ _ (ext x0) (xneg m) (fun k hk => by simp [ext, x0, hk])]
    exact base_two_negative m
  -- hyperplane
  set g : Fin (m + 3) → ℝ := fun i => gcoef (1 / ((2 : ℕ) : ℝ)) (tau 2) (m + 2) i
  have hpos : ∀ x : Fin (m + 3) → ℝ, x ≠ 0 → g ⬝ᵥ x = 0 →
      0 < star x ⬝ᵥ (carryMatrix 2 (m + 3) *ᵥ x) := by
    intro x hx hgx
    rw [quad_eq]
    apply base_two_pos_on_hyperplane (m + 2) (ext x) (ext_ne_zero x hx)
    rw [← hgx, dotProduct, ← Fin.sum_univ_eq_sum_range
      (fun k => gcoef (1 / ((2 : ℕ) : ℝ)) (tau 2) (m + 2) k * ext x k)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ext, g]
  refine ⟨⟨x0, hneg⟩, g, ?_, hpos⟩
  intro hg0
  have hx0 : x0 ≠ 0 := by
    intro h; rw [h] at hneg; simp at hneg
  have := hpos x0 hx0 (by rw [hg0]; simp)
  linarith

/-- **Theorem 2, eigenvalue form.** For every `n ≥ 3` the base-2 carry matrix has exactly one
negative eigenvalue and all its other eigenvalues are positive (in particular it is invertible). -/
theorem base_two_eigenvalues (n : ℕ) (hn : 3 ≤ n) :
    ∃ i₀, (carryMatrix_isHermitian 2 n).eigenvalues i₀ < 0 ∧
      ∀ j, j ≠ i₀ → 0 < (carryMatrix_isHermitian 2 n).eigenvalues j := by
  obtain ⟨hneg, g, _, hpos⟩ := base_two_inertia n hn
  exact inertia_of_hyperplane _ hneg ⟨g, hpos⟩

end CarryFlatModel
