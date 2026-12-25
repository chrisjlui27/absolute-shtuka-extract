import Mathlib

/-!
# A Courant–Fischer step: negative vector + positive hyperplane ⇒ inertia `(n-1, 0, 1)`

For a real symmetric matrix `M`, if some `x` has `xᵀMx < 0` and `M` is positive definite on a
hyperplane `g ⬝ᵥ x = 0`, then exactly one eigenvalue is negative and all others are positive.
-/

open Matrix

namespace CarryFlatModel

variable {n : ℕ}

lemma eig_dot {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) (i j : Fin n) :
    (⇑(hM.eigenvectorBasis i) : Fin n → ℝ) ⬝ᵥ (⇑(hM.eigenvectorBasis j) : Fin n → ℝ)
      = if i = j then 1 else 0 := by
  have h := (hM.eigenvectorBasis).orthonormal
  rw [orthonormal_iff_ite] at h
  have := h j i
  rw [EuclideanSpace.inner_eq_star_dotProduct] at this
  simpa [eq_comm] using this

lemma quad_combo {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) (i j : Fin n) (hij : i ≠ j)
    (α β : ℝ) :
    let v := fun k => (⇑(hM.eigenvectorBasis k) : Fin n → ℝ)
    star (α • v i + β • v j) ⬝ᵥ (M *ᵥ (α • v i + β • v j))
      = α ^ 2 * hM.eigenvalues i + β ^ 2 * hM.eigenvalues j := by
  intro v
  have hi := hM.mulVec_eigenvectorBasis i
  have hj := hM.mulVec_eigenvectorBasis j
  simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul]
  change (α • v i + β • v j) ⬝ᵥ (α • (M *ᵥ v i) + β • (M *ᵥ v j)) = _
  rw [hi, hj]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have e1 := eig_dot hM i i; have e2 := eig_dot hM i j; have e3 := eig_dot hM j i
  have e4 := eig_dot hM j j
  simp only [if_true, if_neg hij, if_neg (Ne.symm hij)] at e1 e2 e3 e4
  simp only [v] at *
  rw [e1, e2, e3, e4]
  ring

lemma quad_single {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) (i : Fin n) :
    star (⇑(hM.eigenvectorBasis i) : Fin n → ℝ) ⬝ᵥ (M *ᵥ ⇑(hM.eigenvectorBasis i))
      = hM.eigenvalues i := by
  rw [hM.mulVec_eigenvectorBasis i, star_trivial, dotProduct_smul, eig_dot hM i i]
  simp

lemma eig_ne_zero {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) (i : Fin n) :
    (⇑(hM.eigenvectorBasis i) : Fin n → ℝ) ≠ 0 := by
  intro h
  have := eig_dot hM i i
  rw [h] at this
  simp at this

/-- **Inertia from a negative vector and a positive hyperplane.** -/
theorem inertia_of_hyperplane {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (hneg : ∃ x : Fin n → ℝ, star x ⬝ᵥ (M *ᵥ x) < 0)
    (hhyp : ∃ g : Fin n → ℝ, ∀ x : Fin n → ℝ, x ≠ 0 → g ⬝ᵥ x = 0 → 0 < star x ⬝ᵥ (M *ᵥ x)) :
    ∃ i₀, hM.eigenvalues i₀ < 0 ∧ ∀ j, j ≠ i₀ → 0 < hM.eigenvalues j := by
  obtain ⟨x0, hx0⟩ := hneg
  obtain ⟨g, hg⟩ := hhyp
  set v := fun k => (⇑(hM.eigenvectorBasis k) : Fin n → ℝ) with hv
  -- some eigenvalue is negative
  have hex : ∃ i₀, hM.eigenvalues i₀ < 0 := by
    by_contra h
    push Not at h
    have hpsd : M.PosSemidef := hM.posSemidef_iff_eigenvalues_nonneg.mpr h
    have := (posSemidef_iff_dotProduct_mulVec.mp hpsd).2 x0
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨i₀, hi₀, fun j hj => ?_⟩
  by_contra hle
  push Not at hle
  -- combine the two eigenvectors to land in the hyperplane
  set α := g ⬝ᵥ v j
  set β := -(g ⬝ᵥ v i₀)
  have hgy : g ⬝ᵥ (α • v i₀ + β • v j) = 0 := by
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, α, β]; ring
  by_cases hab : α = 0 ∧ β = 0
  · -- then `v i₀` itself is in the hyperplane
    have hg0 : g ⬝ᵥ v i₀ = 0 := by have := hab.2; simp only [β, neg_eq_zero] at this; exact this
    have := hg (v i₀) (eig_ne_zero hM i₀) hg0
    rw [quad_single] at this
    linarith
  · have hy : α • v i₀ + β • v j ≠ 0 := by
      intro h0
      have h1 := congrArg (fun z => z ⬝ᵥ v i₀) h0
      have h2 := congrArg (fun z => z ⬝ᵥ v j) h0
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at h1 h2
      rw [eig_dot hM i₀ i₀, eig_dot hM j i₀, if_neg hj] at h1
      rw [eig_dot hM i₀ j, eig_dot hM j j, if_neg (Ne.symm hj)] at h2
      simp at h1 h2
      exact hab ⟨h1, h2⟩
    have := hg _ hy hgy
    rw [quad_combo hM i₀ j (Ne.symm hj) α β] at this
    nlinarith [sq_nonneg α, sq_nonneg β]

end CarryFlatModel
