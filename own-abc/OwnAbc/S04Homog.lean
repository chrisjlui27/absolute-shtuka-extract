import Mathlib

/-!
# Step 4: re-homogenization and Teichmüller rescaling (polynomial side)

Our own. `H N F` multiplies each monomial `a` of `F` by `v₀ ^ (N − wt a)`. If `F` avoids `v₀` and has weight `≤ N`,
then evaluating `H N F` at a point whose `v₀`-coordinate is a unit `c` is `c^N` times evaluating `F` at the rescaled
point `c^(−wt v) y_v` (whose `v₀`-coordinate is `1`). So vanishing transfers.
-/

namespace OwnAbc.Step4

open MvPolynomial Finset

variable {σ K : Type*} [Field K]

/-- Re-homogenization at total weight `N`, with homogenizing variable `v₀`. -/
noncomputable def H (wt : σ → ℕ) (v₀ : σ) (N : ℕ) (F : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ a ∈ F.support, monomial (a + Finsupp.single v₀ (N - Finsupp.weight wt a)) (F.coeff a)

theorem eval_H (wt : σ → ℕ) (v₀ : σ) (N : ℕ) (F : MvPolynomial σ K) (y : σ → K) :
    eval y (H wt v₀ N F) =
      ∑ a ∈ F.support, F.coeff a * (a.prod fun v e => y v ^ e) * y v₀ ^ (N - Finsupp.weight wt a) := by
  rw [H, map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [eval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), mul_assoc]

theorem eval_rescale (wt : σ → ℕ) (F : MvPolynomial σ K) (y : σ → K) (c : K) :
    eval (fun v => c⁻¹ ^ wt v * y v) F =
      ∑ a ∈ F.support, F.coeff a * (c⁻¹ ^ Finsupp.weight wt a * (a.prod fun v e => y v ^ e)) := by
  rw [eval_eq]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  rw [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  rw [smul_eq_mul, mul_pow, ← pow_mul, mul_comm (wt v)]

/-- **Vanishing transfers through re-homogenization and rescaling.** -/
theorem eval_rescale_eq_zero (wt : σ → ℕ) (v₀ : σ) (N : ℕ) (F : MvPolynomial σ K)
    (hN : ∀ a ∈ F.support, Finsupp.weight wt a ≤ N) (y : σ → K) {c : K} (hc : c ≠ 0) (hy : y v₀ = c)
    (h : eval y (H wt v₀ N F) = 0) :
    eval (fun v => c⁻¹ ^ wt v * y v) F = 0 := by
  have key : c ^ N * eval (fun v => c⁻¹ ^ wt v * y v) F = eval y (H wt v₀ N F) := by
    rw [eval_rescale, eval_H, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [hy, ← Nat.sub_add_cancel (hN a ha), pow_add, Nat.add_sub_cancel, inv_pow]
    field_simp
  rw [h] at key
  exact (mul_eq_zero.1 key).resolve_left (pow_ne_zero _ hc)

end OwnAbc.Step4
