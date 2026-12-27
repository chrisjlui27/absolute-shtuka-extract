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

/-! ## Linearity and multiplicativity of `H` -/

theorem H_eq_sum_of_subset (wt : σ → ℕ) (v₀ : σ) (N : ℕ) (F : MvPolynomial σ K)
    {S : Finset (σ →₀ ℕ)} (hS : F.support ⊆ S) :
    H wt v₀ N F = ∑ a ∈ S, monomial (a + Finsupp.single v₀ (N - Finsupp.weight wt a)) (F.coeff a) := by
  rw [H]
  refine sum_subset hS fun a _ ha => ?_
  rw [notMem_support_iff.1 ha, monomial_zero]

theorem H_add (wt : σ → ℕ) (v₀ : σ) (N : ℕ) (F G : MvPolynomial σ K) :
    H wt v₀ N (F + G) = H wt v₀ N F + H wt v₀ N G := by
  classical
  rw [H_eq_sum_of_subset wt v₀ N (F + G) (S := F.support ∪ G.support) support_add,
    H_eq_sum_of_subset wt v₀ N F (S := F.support ∪ G.support) subset_union_left,
    H_eq_sum_of_subset wt v₀ N G (S := F.support ∪ G.support) subset_union_right, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [show (F + G).coeff a = F.coeff a + G.coeff a by simp, map_add]

theorem H_zero (wt : σ → ℕ) (v₀ : σ) (N : ℕ) : H wt v₀ N (0 : MvPolynomial σ K) = 0 := by
  simp [H]

theorem H_monomial (wt : σ → ℕ) (v₀ : σ) (N : ℕ) (a : σ →₀ ℕ) (r : K) :
    H wt v₀ N (monomial a r) = monomial (a + Finsupp.single v₀ (N - Finsupp.weight wt a)) r := by
  classical
  rw [H_eq_sum_of_subset wt v₀ N _ (S := {a}) support_monomial_subset, sum_singleton, coeff_monomial,
    if_pos rfl]

theorem H_sum {α : Type*} (wt : σ → ℕ) (v₀ : σ) (N : ℕ) (s : Finset α) (F : α → MvPolynomial σ K) :
    H wt v₀ N (∑ i ∈ s, F i) = ∑ i ∈ s, H wt v₀ N (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [H_zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, H_add, ih]

/-- `H` is multiplicative when the weights fit under the two budgets. -/
theorem H_mul (wt : σ → ℕ) (v₀ : σ) {N₁ N₂ : ℕ} (F G : MvPolynomial σ K)
    (hF : ∀ a ∈ F.support, Finsupp.weight wt a ≤ N₁) (hG : ∀ b ∈ G.support, Finsupp.weight wt b ≤ N₂) :
    H wt v₀ (N₁ + N₂) (F * G) = H wt v₀ N₁ F * H wt v₀ N₂ G := by
  classical
  conv_lhs => rw [F.as_sum, G.as_sum, sum_mul_sum]
  simp only [H_sum]
  rw [show H wt v₀ N₁ F = ∑ a ∈ F.support,
      monomial (a + Finsupp.single v₀ (N₁ - Finsupp.weight wt a)) (F.coeff a) from rfl,
    show H wt v₀ N₂ G = ∑ b ∈ G.support,
      monomial (b + Finsupp.single v₀ (N₂ - Finsupp.weight wt b)) (G.coeff b) from rfl, sum_mul_sum]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  rw [monomial_mul, H_monomial, monomial_mul, map_add]
  congr 1
  have h1 := hF a ha; have h2 := hG b hb
  have e : N₁ + N₂ - (Finsupp.weight wt a + Finsupp.weight wt b) =
      (N₁ - Finsupp.weight wt a) + (N₂ - Finsupp.weight wt b) := by omega
  rw [e, Finsupp.single_add]
  congr 1
  abel

end OwnAbc.Step4
