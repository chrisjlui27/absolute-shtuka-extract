import Mathlib

/-!
# The every-prime slope of the addition tensor of ℤ/ℓ^k: Lean-checked pieces

Thread "Test the every-prime route to the radical" (Dec 25 2026).
Memo: `research/every-prime-radical/every-prime-radical-memo.md` in the project files.

Setting (plain math, see memo): `V(T; ε)` is the valued support functional of a
ℤ_ℓ-tensor, `σ_ℓ(k)` its slope at the generic end ε = 1 on the addition tensor of
ℤ/ℓ^k.  The memo proves `τ_ℓ(k) ≤ σ_ℓ(k) ≤ τ_ℓ(k) + 1/(ℓ-1) + (k+1)/(2ℓ^k)`.

This file checks the pieces that are finite algebra or ultrametric estimates:

* `norm_det_le_prod` : ultrametric Hadamard bound, the analytic core of the upper
  bound (the determinant of multiplication by `x` between two normed lattices);
* `norm_det_le_scaled` : the scaled form used in the memo (`‖a i j‖ ≤ c·r j / s i`);
* `sum_totient_prime_pow` : `∑_{j=1}^k φ(ℓ^j) = ℓ^k - 1` (dimension count of the
  cyclotomic components of ℚ_ℓ[ℤ/ℓ^k]);
* `disc_sum_identity` : `∑_{j=1}^k v_ℓ disc ℚ_ℓ(ζ_{ℓ^j}) = kℓ^k − 2(ℓ^k−1)/(ℓ−1)`,
  i.e. the index of ℤ_ℓ[ℤ/ℓ^k] in its maximal order is `(ℓ^k − 1)/(ℓ − 1)`;
* `tau` and its closed form, `half_le_tau`, `tau_lt_limit`: the lower value is
  `((ℓ+1)(1+ℓ+⋯+ℓ^{k−1}) − k) / (2ℓ^k)`, at least 1/2 and below `(ℓ+1)/(2(ℓ−1))`;
* `excess_valuation_le` : the gap estimate `∑ gᵢ pᵢ ≤ e/(ℓ−1)` behind the
  expected-valuation step.
-/

open Finset BigOperators

namespace EveryPrime

/-! ## Ultrametric Hadamard bound -/

/-- Over a nonarchimedean field the determinant is at most the product of
column bounds. -/
theorem norm_det_le_prod {K : Type*} [NormedField K] [IsUltrametricDist K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (r : Fin n → ℝ) (hr : ∀ j, 0 ≤ r j)
    (h : ∀ i j, ‖A i j‖ ≤ r j) : ‖A.det‖ ≤ ∏ j, r j := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (Finset.prod_nonneg fun j _ => hr j) ?_
  intro σ _
  calc ‖(Equiv.Perm.sign σ : ℤ) • ∏ i, A (σ i) i‖
      ≤ ‖∏ i, A (σ i) i‖ := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    _ = ∏ i, ‖A (σ i) i‖ := by rw [norm_prod]
    _ ≤ ∏ i, r i := by gcongr with i; exact h _ _

/-- Scaled form: if the matrix of a linear map between two diagonal norms satisfies
`‖a i j‖ ≤ c · r j / s i` then `‖det a‖ ≤ c^n · ∏ r / ∏ s`.  With `a` the matrix of
multiplication by `x`, `c = ‖x‖₁`, `r` the `N₂`-norms and `s` the `N₃`-norms of
orthogonal bases, this is `log|N x| ≤ n log‖x‖₁ + log det N₂ − log det N₃`. -/
theorem norm_det_le_scaled {K : Type*} [NormedField K] [IsUltrametricDist K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (c : ℝ) (r s : Fin n → ℝ) (hc : 0 ≤ c)
    (hr : ∀ j, 0 ≤ r j) (hs : ∀ i, 0 < s i)
    (h : ∀ i j, ‖A i j‖ ≤ c * r j / s i) :
    ‖A.det‖ ≤ c ^ n * (∏ j, r j) / ∏ i, s i := by
  rw [Matrix.det_apply]
  have hS : 0 < ∏ i, s i := Finset.prod_pos fun i _ => hs i
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (div_nonneg (mul_nonneg (pow_nonneg hc _) (Finset.prod_nonneg fun j _ => hr j)) hS.le) ?_
  intro σ _
  calc ‖(Equiv.Perm.sign σ : ℤ) • ∏ i, A (σ i) i‖
      ≤ ‖∏ i, A (σ i) i‖ := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    _ = ∏ i, ‖A (σ i) i‖ := by rw [norm_prod]
    _ ≤ ∏ i, (c * r i / s (σ i)) := by gcongr with i; exact h _ _
    _ = c ^ n * (∏ j, r j) / ∏ i, s i := by
        rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        congr 1
        exact Equiv.prod_comp σ s

/-! ## Dimension and discriminant counts for ℚ_ℓ[ℤ/ℓ^k] -/

/-- The cyclotomic components ℚ_ℓ(ζ_{ℓ^j}), `1 ≤ j ≤ k`, have total dimension `ℓ^k − 1`. -/
theorem sum_totient_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ j ∈ range k, Nat.totient (p ^ (j + 1))) + 1 = p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.totient_prime_pow_succ hp, add_right_comm, ih]
    have h1 : 1 ≤ p := hp.one_lt.le
    rw [pow_succ]
    zify [h1]
    ring

/-- `(ℓ−1) · ∑_{j=1}^k ℓ^{j−1}(j(ℓ−1)−1) = (ℓ−1)kℓ^k − 2(ℓ^k − 1)`.
The summand is `v_ℓ disc ℚ_ℓ(ζ_{ℓ^j})`.  Since `v_ℓ disc ℤ_ℓ[ℤ/ℓ^k] = kℓ^k`, the index
`ι` of the group ring in its maximal order satisfies `2ι = 2(ℓ^k−1)/(ℓ−1)`. -/
theorem disc_sum_identity (l : ℤ) (k : ℕ) :
    (l - 1) * ∑ j ∈ range k, l ^ j * ((j + 1) * (l - 1) - 1)
      = (l - 1) * k * l ^ k - 2 * (l ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- `(ℓ − 1)(1 + ℓ + ⋯ + ℓ^{k−1}) = ℓ^k − 1`, so `ι = 1 + ℓ + ⋯ + ℓ^{k−1}`. -/
theorem geom_index (l : ℚ) (k : ℕ) :
    (l - 1) * ∑ j ∈ range k, l ^ j = l ^ k - 1 := by
  rw [mul_comm, geom_sum_mul]

/-! ## The lower value τ_ℓ(k) -/

/-- `τ_ℓ(k) = −(1/ℓ^k) log_ℓ det(S)`, the volume per dimension of the spectral norm of
ℚ_ℓ[ℤ/ℓ^k] relative to the group ring: `ι + (ℓ^k − 1 − k)/2` divided by `ℓ^k`. -/
noncomputable def tau (l : ℚ) (k : ℕ) : ℚ :=
  ((∑ j ∈ range k, l ^ j) + ((l ^ k - 1) - k) / 2) / l ^ k

/-- Closed form: `τ = ((ℓ+1)(1+ℓ+⋯+ℓ^{k−1}) − k)/(2ℓ^k)`. -/
theorem tau_closed (l : ℚ) (k : ℕ) :
    tau l k = ((l + 1) * (∑ j ∈ range k, l ^ j) - k) / (2 * l ^ k) := by
  have hg : l ^ k - 1 = (l - 1) * ∑ j ∈ range k, l ^ j := (geom_index l k).symm
  unfold tau
  rw [hg]
  by_cases hl : l ^ k = 0
  · simp [hl]
  · field_simp
    ring

lemma geom_ge_card (l : ℚ) (hl : 1 ≤ l) (k : ℕ) : (k : ℚ) ≤ ∑ j ∈ range k, l ^ j := by
  have : ∑ j ∈ range k, (1 : ℚ) ≤ ∑ j ∈ range k, l ^ j :=
    Finset.sum_le_sum fun j _ => one_le_pow₀ hl
  simpa using this

/-- `τ_ℓ(k) ≥ 1/2` for every depth `k ≥ 1` (equality at `k = 1`). -/
theorem half_le_tau (l : ℚ) (hl : 2 ≤ l) (k : ℕ) (hk : 1 ≤ k) : 1 / 2 ≤ tau l k := by
  rw [tau_closed]
  have hq : 0 < l ^ k := pow_pos (by linarith) k
  have hG := geom_ge_card l (by linarith) k
  have hg : l ^ k = (l - 1) * (∑ j ∈ range k, l ^ j) + 1 := by
    have := geom_index l k; linarith
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
  nlinarith

theorem tau_one (l : ℚ) (hl : l ≠ 0) : tau l 1 = 1 / 2 := by
  rw [tau_closed]; simp; field_simp

/-- `τ_ℓ(k) < (ℓ+1)/(2(ℓ−1))`, uniformly in the depth `k`. -/
theorem tau_lt_limit (l : ℚ) (hl : 2 ≤ l) (k : ℕ) (hk : 1 ≤ k) :
    tau l k < (l + 1) / (2 * (l - 1)) := by
  rw [tau_closed]
  have hq : 0 < l ^ k := pow_pos (by linarith) k
  have hg : l ^ k = (l - 1) * (∑ j ∈ range k, l ^ j) + 1 := by
    have := geom_index l k; linarith
  rw [div_lt_div_iff₀ (by positivity) (by linarith)]
  have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have hG : 0 ≤ ∑ j ∈ range k, l ^ j :=
    Finset.sum_nonneg fun j _ => pow_nonneg (by linarith) j
  nlinarith

/-! ## Expected excess valuation -/

/-- Gaps `gᵢ ≤ e` weighted by tail probabilities `pᵢ ≤ ℓ^{−(i+1)}` sum to at most
`e/(ℓ−1)`. This is `E[v_ℓ(x_t) − μ_t] ≤ 1/(ℓ−1)` for `x` Haar-random in a lattice. -/
theorem excess_valuation_le (l e : ℝ) (hl : 2 ≤ l) (he : 0 ≤ e) (N : ℕ) (g p : ℕ → ℝ)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ e) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ (1 / l) ^ (i + 1)) :
    ∑ i ∈ range N, g i * p i ≤ e / (l - 1) := by
  have hl1 : 0 < l - 1 := by linarith
  have hx0 : 0 ≤ 1 / l := by positivity
  have hx1 : 1 / l < 1 := by rw [div_lt_one (by linarith)]; linarith
  set x := 1 / l with hxdef
  have hgeom : (1 - x) * ∑ i ∈ range N, x ^ i = 1 - x ^ N := mul_neg_geom_sum x N
  have hS : ∑ i ∈ range N, x ^ (i + 1) = x * ∑ i ∈ range N, x ^ i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have hS0 : 0 ≤ ∑ i ∈ range N, x ^ i := Finset.sum_nonneg fun i _ => pow_nonneg hx0 i
  have hxN : 0 ≤ x ^ N := pow_nonneg hx0 N
  have hkey : (∑ i ∈ range N, x ^ (i + 1)) * (l - 1) ≤ 1 := by
    have hlx : x * l = 1 := by rw [hxdef]; field_simp
    have : (∑ i ∈ range N, x ^ (i + 1)) * (l - 1) = l * x * ((1 - x) * ∑ i ∈ range N, x ^ i) := by
      rw [hS]; have : l - 1 = l * (1 - x) := by rw [mul_sub, mul_one, mul_comm, hlx]
      rw [this]; ring
    rw [this, hgeom, mul_comm l x, hlx]; linarith
  calc ∑ i ∈ range N, g i * p i ≤ ∑ i ∈ range N, e * x ^ (i + 1) :=
        Finset.sum_le_sum fun i _ => mul_le_mul (hg i).2 (hp i).2 (hp i).1 he
    _ = e * ∑ i ∈ range N, x ^ (i + 1) := by rw [Finset.mul_sum]
    _ ≤ e / (l - 1) := by
        rw [le_div_iff₀ hl1, mul_assoc]
        exact mul_le_of_le_one_right he hkey

end EveryPrime
