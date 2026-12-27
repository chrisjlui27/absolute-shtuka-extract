import OwnAbc.S04Homog

/-!
# Step 4: re-homogenizing after setting `t₀ = 1`

Status: **ours** (Mathlib only). `one v₀` sets the homogenizing variable to `1`. For a polynomial `G` that is
homogeneous of weight `W` (with `v₀` of weight `1`), `H_W (one G) = G`: the padding puts back exactly the powers of
`v₀` that were removed. With `H_mul` this gives `H_N (one G · Y) = G · H_{N−W} Y`.
-/

namespace OwnAbc.Step4

open MvPolynomial Finset

variable {σ K : Type*} [Field K] [DecidableEq σ] (wt : σ → ℕ) (v₀ : σ)

/-- Set `v₀ = 1`. -/
noncomputable def one : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun v => if v = v₀ then 1 else X v

theorem one_monomial (a : σ →₀ ℕ) (c : K) : one v₀ (monomial a c) = monomial (a.erase v₀) c := by
  rw [one, aeval_monomial, monomial_eq, algebraMap_eq]
  congr 1
  conv_lhs => rw [← Finsupp.erase_add_single v₀ a]
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), if_pos rfl, one_pow, mul_one]
  refine Finsupp.prod_congr fun v hv => ?_
  rw [if_neg (by rintro rfl; simp at hv)]

theorem weight_erase (a : σ →₀ ℕ) : Finsupp.weight wt a = Finsupp.weight wt (a.erase v₀) + a v₀ * wt v₀ := by
  conv_lhs => rw [← Finsupp.erase_add_single v₀ a]
  rw [map_add, Finsupp.weight_apply (f := Finsupp.single _ _), Finsupp.sum_single_index (by simp), smul_eq_mul]

/-- **`H_W ∘ one` is the identity on polynomials homogeneous of weight `W`.** -/
theorem H_one (hv₀ : wt v₀ = 1) {W : ℕ} (G : MvPolynomial σ K) (hG : ∀ a ∈ G.support, Finsupp.weight wt a = W) :
    H wt v₀ W (one v₀ G) = G := by
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  rw [map_sum, H_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [one_monomial, H_monomial]
  congr 1
  have h := hG a ha
  rw [weight_erase wt v₀ a, hv₀, mul_one] at h
  rw [← h, Nat.add_sub_cancel_left, Finsupp.erase_add_single]

theorem weight_one_le (hv₀ : wt v₀ = 1) {W : ℕ} (G : MvPolynomial σ K) (hG : ∀ a ∈ G.support, Finsupp.weight wt a = W) :
    ∀ b ∈ (one v₀ G).support, Finsupp.weight wt b ≤ W := by
  intro b hb
  conv at hb => rw [G.as_sum, map_sum]
  obtain ⟨a, ha, hb⟩ := Finset.mem_biUnion.1 (support_sum hb)
  rw [one_monomial] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb), ← hG a ha, weight_erase wt v₀ a]
  exact Nat.le_add_right _ _

/-- **Factoring a homogeneous polynomial out of `H`.** -/
theorem H_one_mul (hv₀ : wt v₀ = 1) {W N : ℕ} (hWN : W ≤ N) (G Y : MvPolynomial σ K)
    (hG : ∀ a ∈ G.support, Finsupp.weight wt a = W) (hY : ∀ b ∈ Y.support, Finsupp.weight wt b ≤ N - W) :
    H wt v₀ N (one v₀ G * Y) = G * H wt v₀ (N - W) Y := by
  conv_lhs => rw [← Nat.add_sub_cancel' hWN]
  rw [H_mul wt v₀ _ _ (weight_one_le wt v₀ hv₀ G hG) hY, H_one wt v₀ hv₀ G hG]

end OwnAbc.Step4
