import Mathlib

/-!
# The carry kernel `C₀` and its dual pivot recursion (abstract part)

This file is pure finite algebra. It does not know what `τ` is.

Setting (memo `research/pairing-flat-model`, §1). Fix `L > 0`, `0 < ρ`, and a sequence `τ : ℕ → ℝ`
with `τ 0 = 0`. The orbit-average carry matrix of size `n` is

  `C₀ n k l = (n - max k l) * L - ρ ^ (max k l - min k l) * τ (min k l)`,  `k, l < n`.

The hand proof goes Schur complement → Löwner inversion → tridiagonal LDL. Here we avoid matrix
inversion altogether and prove a *primal–dual inequality* instead:

  `L * F(x) ≥ L² * Σ_j (S_j - v_j / L)² + (P_{n-1}(c) - c_{n-1}²)`

where `F` is the quadratic form of `C₀ n`, `S_j` are partial sums of `x`, and `c = c(x)` is an explicit
"dual vector" (linear in `x`). The bracket is the memo's tridiagonal form `Q_m`, and the pivot lemma
`P_pivot` is the memo's recursion `ψ_k = F(λ_k, ψ_{k-1})`, phrased as a 2×2 step condition `StepOK`
that is monotone in `λ` by inspection (no calculus needed).
-/

open Finset

namespace CarryFlatModel

/-! ## The dual side: pivots -/

/-- The 2×2 pivot step: if the partial form is `≥ γ c_{k-1}²`, adding level `k` keeps it `≥ γ c_k²`. -/
def StepOK (γ ρ lam : ℝ) : Prop :=
  ∀ x y : ℝ, γ * y ^ 2 ≤ γ * x ^ 2 + lam * (y - ρ * x) ^ 2 - (y - x) ^ 2

lemma StepOK.mono {γ ρ lam lam' : ℝ} (h : StepOK γ ρ lam) (hl : lam ≤ lam') :
    StepOK γ ρ lam' := by
  intro x y
  have := h x y
  nlinarith [sq_nonneg (y - ρ * x)]

/-- A sufficient (and necessary) condition for `StepOK`, as an explicit 2×2 determinant test. -/
lemma stepOK_of_det {γ ρ lam : ℝ} (ha : 0 < γ + lam * ρ ^ 2 - 1)
    (hdet : (1 - lam * ρ) ^ 2 ≤ (γ + lam * ρ ^ 2 - 1) * (lam - 1 - γ)) : StepOK γ ρ lam := by
  intro x y
  set a := γ + lam * ρ ^ 2 - 1
  set b := 1 - lam * ρ
  set c := lam - 1 - γ
  have key : γ * x ^ 2 + lam * (y - ρ * x) ^ 2 - (y - x) ^ 2 - γ * y ^ 2
      = a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by simp only [a, b, c]; ring
  have h2 : a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) = (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by
    ring
  have h3 : 0 ≤ a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) := by
    rw [h2]; have : 0 ≤ a * c - b ^ 2 := by linarith
    positivity
  have h4 : 0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
    by_contra hneg; push Not at hneg; nlinarith
  linarith

/-- The partial dual form `P_m(c) = Σ_{i<m} (λ_{i+1} (c_{i+1} - ρ c_i)² - (c_{i+1} - c_i)²)`. -/
noncomputable def P (ρ : ℝ) (lam c : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ range m, (lam (i + 1) * (c (i + 1) - ρ * c i) ^ 2 - (c (i + 1) - c i) ^ 2)

/-- **Pivot lemma** (memo §1 step 3–4, as an induction on quadratic forms). If every level passes the
2×2 step with floor `γ` and positive interior pivot, then `P_m(c) ≥ γ c_m²`, and `P_m(c) = 0` with
`c_m = 0` forces `c ≡ 0` on `[0, m]`. -/
theorem P_pivot {γ ρ : ℝ} {lam : ℕ → ℝ} (hstep : ∀ k, StepOK γ ρ (lam (k + 1)))
    (hpiv : ∀ k, 0 < γ + lam (k + 1) * ρ ^ 2 - 1) (c : ℕ → ℝ) (hc0 : c 0 = 0) :
    ∀ m, γ * c m ^ 2 ≤ P ρ lam c m ∧ (c m = 0 → P ρ lam c m = 0 → ∀ k ≤ m, c k = 0) := by
  intro m
  induction m with
  | zero =>
    refine ⟨by simp [P, hc0], fun _ _ k hk => ?_⟩
    have : k = 0 := by omega
    subst this; exact hc0
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hP : P ρ lam c (m + 1) = P ρ lam c m +
        (lam (m + 1) * (c (m + 1) - ρ * c m) ^ 2 - (c (m + 1) - c m) ^ 2) := by
      simp only [P, sum_range_succ]
    refine ⟨?_, ?_⟩
    · have := hstep m (c m) (c (m + 1)); rw [hP]; linarith
    · intro hcm hPm
      rw [hP, hcm] at hPm
      have hpos := hpiv m
      have hsq : (γ + lam (m + 1) * ρ ^ 2 - 1) * c m ^ 2 ≤ 0 := by nlinarith
      have hcm' : c m = 0 := by
        have h0 : c m ^ 2 ≤ 0 := by
          by_contra h; push Not at h; nlinarith
        have : c m ^ 2 = 0 := le_antisymm h0 (sq_nonneg _)
        exact pow_eq_zero_iff (two_ne_zero) |>.mp this
      have hPm' : P ρ lam c m = 0 := by
        rw [hcm'] at hPm ih1; nlinarith
      intro k hk
      rcases Nat.lt_or_ge k (m + 1) with h | h
      · exact ih2 hcm' hPm' k (by omega)
      · have : k = m + 1 := by omega
        subst this; exact hcm

/-! ## The primal side -/

/-- The orbit-average carry matrix `C₀` (memo §5.7 of `pairing-mi-clause`), with abstract `L, ρ, τ`. -/
noncomputable def C0 (L ρ : ℝ) (τ : ℕ → ℝ) (n k l : ℕ) : ℝ :=
  ((n : ℝ) - ((max k l : ℕ) : ℝ)) * L - ρ ^ (max k l - min k l) * τ (min k l)

/-- Its quadratic form on `x` restricted to `range n`. -/
noncomputable def F (L ρ : ℝ) (τ : ℕ → ℝ) (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range n, ∑ l ∈ range n, C0 L ρ τ n k l * x k * x l

/-- Rescaled clock `r_m = τ_m / ρ^{2m}` (the memo's `b^{2m} τ_m`). -/
noncomputable def r (ρ : ℝ) (τ : ℕ → ℝ) (m : ℕ) : ℝ := τ m / ρ ^ (2 * m)

/-- Increments `a_i = r_{i+1} - r_i` (variance increments of the carry process). -/
noncomputable def a (ρ : ℝ) (τ : ℕ → ℝ) (i : ℕ) : ℝ := r ρ τ (i + 1) - r ρ τ i

/-- Partial sums `S_j = Σ_{k ≤ j} x_k` (within `range n`). -/
noncomputable def S (n : ℕ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ range n, if k ≤ j then x k else 0

/-- Tails `T_i = Σ_{i < k < n} ρ^k x_k`. -/
noncomputable def T (ρ : ℝ) (n : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ k ∈ range n, if i < k then ρ ^ k * x k else 0

lemma count_eq (n k l : ℕ) (hk : k < n) (hl : l < n) :
    ((n : ℝ) - ((max k l : ℕ) : ℝ)) = ∑ j ∈ range n, if k ≤ j ∧ l ≤ j then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole]
  have : (range n).filter (fun j => k ≤ j ∧ l ≤ j) = Ico (max k l) n := by
    ext j; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, Nat.card_Ico, Nat.cast_sub (by omega)]

lemma tele_r (ρ : ℝ) (τ : ℕ → ℝ) (hτ0 : τ 0 = 0) (n k l : ℕ) (hk : k < n) (hl : l < n) :
    r ρ τ (min k l) = ∑ i ∈ range n, if i < k ∧ i < l then a ρ τ i else 0 := by
  rw [← Finset.sum_filter]
  have : (range n).filter (fun i => i < k ∧ i < l) = range (min k l) := by
    ext i; simp only [mem_filter, mem_range]; omega
  rw [this]
  simp only [a]
  rw [Finset.sum_range_sub (r ρ τ)]
  simp [r, hτ0]

lemma entry_eq (L ρ : ℝ) (hρ : ρ ≠ 0) (τ : ℕ → ℝ) (hτ0 : τ 0 = 0) (n k l : ℕ) (hk : k < n)
    (hl : l < n) :
    C0 L ρ τ n k l = L * (∑ j ∈ range n, if k ≤ j ∧ l ≤ j then (1 : ℝ) else 0)
      - ρ ^ k * ρ ^ l * ∑ i ∈ range n, if i < k ∧ i < l then a ρ τ i else 0 := by
  rw [← tele_r ρ τ hτ0 n k l hk hl, ← count_eq n k l hk hl, C0, r]
  have hpow : ρ ^ k * ρ ^ l = ρ ^ (max k l - min k l) * ρ ^ (2 * min k l) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [hpow]
  have : ρ ^ (2 * min k l) ≠ 0 := pow_ne_zero _ hρ
  field_simp
  try ring

/-- **Step 1 (Schur + two Markov kernels, made explicit).** `F = L Σ_j S_j² - Σ_i a_i T_i²`. -/
theorem F_eq (L ρ : ℝ) (hρ : ρ ≠ 0) (τ : ℕ → ℝ) (hτ0 : τ 0 = 0) (n : ℕ) (x : ℕ → ℝ) :
    F L ρ τ n x = L * ∑ j ∈ range n, S n x j ^ 2 - ∑ i ∈ range n, a ρ τ i * T ρ n x i ^ 2 := by
  have h1 : ∑ j ∈ range n, S n x j ^ 2 =
      ∑ k ∈ range n, ∑ l ∈ range n,
        (∑ j ∈ range n, if k ≤ j ∧ l ≤ j then (1 : ℝ) else 0) * x k * x l := by
    calc ∑ j ∈ range n, S n x j ^ 2
        = ∑ j ∈ range n, ∑ k ∈ range n, ∑ l ∈ range n,
            (if k ≤ j then x k else 0) * (if l ≤ j then x l else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [S, sq, Finset.sum_mul_sum]
      _ = ∑ k ∈ range n, ∑ l ∈ range n, ∑ j ∈ range n,
            (if k ≤ j then x k else 0) * (if l ≤ j then x l else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
      _ = _ := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hk : k ≤ j <;> by_cases hl : l ≤ j <;> simp [hk, hl]
  have h2 : ∑ i ∈ range n, a ρ τ i * T ρ n x i ^ 2 =
      ∑ k ∈ range n, ∑ l ∈ range n,
        ρ ^ k * ρ ^ l * (∑ i ∈ range n, if i < k ∧ i < l then a ρ τ i else 0) * x k * x l := by
    calc ∑ i ∈ range n, a ρ τ i * T ρ n x i ^ 2
        = ∑ i ∈ range n, ∑ k ∈ range n, ∑ l ∈ range n,
            a ρ τ i * ((if i < k then ρ ^ k * x k else 0) * (if i < l then ρ ^ l * x l else 0)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [T, sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ k ∈ range n, ∑ l ∈ range n, ∑ i ∈ range n,
            a ρ τ i * ((if i < k then ρ ^ k * x k else 0) * (if i < l then ρ ^ l * x l else 0)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
      _ = _ := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hk : i < k <;> by_cases hl : i < l <;> simp [hk, hl] <;> ring
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib, F]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [entry_eq L ρ hρ τ hτ0 n k l (mem_range.1 hk) (mem_range.1 hl)]
  ring

/-! ## The dual vector and the primal–dual inequality -/

/-- `u_i = a_i T_i`. -/
noncomputable def u (ρ : ℝ) (τ : ℕ → ℝ) (n : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ := a ρ τ i * T ρ n x i

/-- `U_k = Σ_{i<k} u_i`. -/
noncomputable def U (ρ : ℝ) (τ : ℕ → ℝ) (n : ℕ) (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, u ρ τ n x i

/-- The dual vector `c_k = ρ^k U_k`, truncated to `k < n` (so `c_0 = 0`, `c_n = 0`). -/
noncomputable def dualVec (ρ : ℝ) (τ : ℕ → ℝ) (n : ℕ) (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < n then ρ ^ k * U ρ τ n x k else 0

/-- `w_k = τ_k - ρ² τ_{k-1}` (the memo's `w_k`). -/
noncomputable def w (ρ : ℝ) (τ : ℕ → ℝ) (k : ℕ) : ℝ := τ k - ρ ^ 2 * τ (k - 1)

/-- `λ_k = L / w_k`. -/
noncomputable def lam (L ρ : ℝ) (τ : ℕ → ℝ) (k : ℕ) : ℝ := L / w ρ τ k

lemma tele (f : ℕ → ℝ) : ∀ n k, k ≤ n →
    ∑ j ∈ range n, (if k ≤ j then f j - f (j + 1) else 0) = f k - f n := by
  intro n
  induction n with
  | zero => intro k hk; have : k = 0 := by omega
            subst this; simp
  | succ n ih =>
    intro k hk
    rw [sum_range_succ]
    rcases Nat.lt_or_ge n k with h | h
    · have hk' : k = n + 1 := by omega
      subst hk'
      have : ∑ j ∈ range n, (if n + 1 ≤ j then f j - f (j + 1) else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by simp at hj; simp; omega
      rw [this]; simp
    · rw [ih k h, if_pos h]; ring

lemma sum_aT2_eq (ρ : ℝ) (τ : ℕ → ℝ) (n : ℕ) (x : ℕ → ℝ) :
    ∑ i ∈ range n, a ρ τ i * T ρ n x i ^ 2 = ∑ k ∈ range n, x k * dualVec ρ τ n x k := by
  calc ∑ i ∈ range n, a ρ τ i * T ρ n x i ^ 2
      = ∑ i ∈ range n, ∑ k ∈ range n, u ρ τ n x i * (if i < k then ρ ^ k * x k else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, u, ← T]; ring
    _ = ∑ k ∈ range n, ∑ i ∈ range n, u ρ τ n x i * (if i < k then ρ ^ k * x k else 0) :=
        Finset.sum_comm
    _ = ∑ k ∈ range n, x k * dualVec ρ τ n x k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := mem_range.1 hk
        rw [dualVec, if_pos hk', U]
        have : ∑ i ∈ range n, u ρ τ n x i * (if i < k then ρ ^ k * x k else 0)
            = ∑ i ∈ (range n).filter (· < k), u ρ τ n x i * (ρ ^ k * x k) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
        rw [this]
        have hf : (range n).filter (· < k) = range k := by
          ext i; simp only [mem_filter, mem_range]; omega
        rw [hf, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

/-- Summation by parts: `Σ_k x_k c_k = Σ_j S_j v_j` with `v_j = c_j - c_{j+1}`. -/
lemma sum_xc_eq (ρ : ℝ) (τ : ℕ → ℝ) (n : ℕ) (x : ℕ → ℝ) :
    ∑ k ∈ range n, x k * dualVec ρ τ n x k =
      ∑ j ∈ range n, S n x j * (dualVec ρ τ n x j - dualVec ρ τ n x (j + 1)) := by
  set c := dualVec ρ τ n x
  have hcn : c n = 0 := by simp [c, dualVec]
  calc ∑ k ∈ range n, x k * c k
      = ∑ k ∈ range n, x k * ∑ j ∈ range n, (if k ≤ j then c j - c (j + 1) else 0) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [tele c n k (mem_range.1 hk).le, hcn, sub_zero]
    _ = ∑ k ∈ range n, ∑ j ∈ range n, (if k ≤ j then x k else 0) * (c j - c (j + 1)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
    _ = ∑ j ∈ range n, ∑ k ∈ range n, (if k ≤ j then x k else 0) * (c j - c (j + 1)) :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [S, Finset.sum_mul]

lemma aT2_eq (L ρ : ℝ) (hL : L ≠ 0) (hρ : ρ ≠ 0) (τ : ℕ → ℝ) (n : ℕ) (x : ℕ → ℝ) (i : ℕ)
    (hi : i + 1 < n) (hw : w ρ τ (i + 1) ≠ 0) :
    L * (a ρ τ i * T ρ n x i ^ 2) =
      lam L ρ τ (i + 1) * (dualVec ρ τ n x (i + 1) - ρ * dualVec ρ τ n x i) ^ 2 := by
  have hi' : i < n := by omega
  have hdiff : dualVec ρ τ n x (i + 1) - ρ * dualVec ρ τ n x i = ρ ^ (i + 1) * u ρ τ n x i := by
    rw [dualVec, dualVec, if_pos hi, if_pos hi', U, U, sum_range_succ]; ring
  have hwa : w ρ τ (i + 1) = ρ ^ (2 * (i + 1)) * a ρ τ i := by
    simp only [w, a, r, Nat.add_sub_cancel]
    have h1 : ρ ^ (2 * (i + 1)) ≠ 0 := pow_ne_zero _ hρ
    have h2 : ρ ^ (2 * i) ≠ 0 := pow_ne_zero _ hρ
    field_simp
    ring
  rw [hdiff, lam, u]
  have hw' := hw
  rw [hwa] at hw' ⊢
  field_simp
  ring

/-- **The primal–dual inequality.** For `n = m + 1`,
`L·F(x) ≥ Σ_j (L S_j - v_j)² + (P_m(c) - c_m²)` with `c = dualVec`, `v_j = c_j - c_{j+1}`. -/
theorem primal_dual (L ρ : ℝ) (hL : 0 < L) (hρ : 0 < ρ) (τ : ℕ → ℝ) (hτ0 : τ 0 = 0)
    (hw : ∀ k, 0 < w ρ τ (k + 1)) (m : ℕ) (x : ℕ → ℝ) :
    ∑ j ∈ range (m + 1), (L * S (m + 1) x j - (dualVec ρ τ (m + 1) x j - dualVec ρ τ (m + 1) x (j + 1))) ^ 2
      + (P ρ (lam L ρ τ) (dualVec ρ τ (m + 1) x) m - dualVec ρ τ (m + 1) x m ^ 2)
      ≤ L * F L ρ τ (m + 1) x := by
  set n := m + 1 with hn
  set c := dualVec ρ τ n x
  set v : ℕ → ℝ := fun j => c j - c (j + 1)
  have hF := F_eq L ρ hρ.ne' τ hτ0 n x
  have hSv : ∑ i ∈ range n, a ρ τ i * T ρ n x i ^ 2 = ∑ j ∈ range n, S n x j * v j := by
    rw [sum_aT2_eq, sum_xc_eq]
  -- L Σ a T² ≥ Σ_{i<m} λ (c_{i+1} - ρ c_i)²
  have hlamterm : ∑ i ∈ range m, lam L ρ τ (i + 1) * (c (i + 1) - ρ * c i) ^ 2
      ≤ L * ∑ i ∈ range n, a ρ τ i * T ρ n x i ^ 2 := by
    rw [hn, sum_range_succ, mul_add, Finset.mul_sum]
    have hlast : 0 ≤ L * (a ρ τ m * T ρ (m + 1) x m ^ 2) := by
      have hTm : T ρ (m + 1) x m = 0 := by
        rw [T]; exact Finset.sum_eq_zero fun k hk => by simp at hk; simp; omega
      rw [hTm]; simp
    have : ∑ i ∈ range m, lam L ρ τ (i + 1) * (c (i + 1) - ρ * c i) ^ 2
        = ∑ i ∈ range m, L * (a ρ τ i * T ρ (m + 1) x i ^ 2) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [aT2_eq L ρ hL.ne' hρ.ne' τ (m + 1) x i (by simp at hi; omega) (hw i).ne']
    rw [this]; linarith
  -- Σ v_j² = Σ_{j<m} (c_{j+1} - c_j)² + c_m²
  have hv2 : ∑ j ∈ range n, v j ^ 2 = ∑ i ∈ range m, (c (i + 1) - c i) ^ 2 + c m ^ 2 := by
    have hcn : c (m + 1) = 0 := by simp [c, dualVec, n]
    rw [hn, sum_range_succ]
    simp only [v, hcn, sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hsq : ∑ j ∈ range n, (L * S n x j - v j) ^ 2
      = L ^ 2 * ∑ j ∈ range n, S n x j ^ 2 - 2 * L * ∑ j ∈ range n, S n x j * v j
        + ∑ j ∈ range n, v j ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hP : P ρ (lam L ρ τ) c m = ∑ i ∈ range m, lam L ρ τ (i + 1) * (c (i + 1) - ρ * c i) ^ 2
      - ∑ i ∈ range m, (c (i + 1) - c i) ^ 2 := by
    rw [P, Finset.sum_sub_distrib]
  rw [hF, hsq, hv2, hP, ← hSv]
  have hSvF := hSv
  nlinarith [hlamterm]

/-! ## From the dual to positivity -/

lemma x_eq_zero_of_S (n : ℕ) (x : ℕ → ℝ) (hS : ∀ j < n, S n x j = 0) : ∀ k < n, x k = 0 := by
  intro k hk
  cases k with
  | zero =>
    have := hS 0 hk
    rw [S] at this
    rwa [Finset.sum_eq_single 0 (fun j _ hj => by simp; omega) (by simp; omega), if_pos le_rfl]
      at this
  | succ k =>
    have h1 := hS (k + 1) hk
    have h0 := hS k (by omega)
    have : S n x (k + 1) - S n x k = x (k + 1) := by
      rw [S, S, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single (k + 1) (fun j _ hj => by split_ifs <;> first | (exfalso; omega) | simp)
        (by simp; omega)]
      simp
    rw [← this, h1, h0]; ring

/-- Positivity from the dual: if the dual bracket `Q = P_m(c) - c_m²` is `≥ 0`, and `Q = 0` forces
`c ≡ 0` on `[0, m]`, then `F(x) > 0` for `x ≠ 0`. -/
theorem F_pos_of_dual (L ρ : ℝ) (hL : 0 < L) (hρ : 0 < ρ) (τ : ℕ → ℝ) (hτ0 : τ 0 = 0)
    (hw : ∀ k, 0 < w ρ τ (k + 1)) (m : ℕ) (x : ℕ → ℝ) (hx : ∃ k < m + 1, x k ≠ 0)
    (hQ : 0 ≤ P ρ (lam L ρ τ) (dualVec ρ τ (m + 1) x) m - dualVec ρ τ (m + 1) x m ^ 2)
    (hQ0 : P ρ (lam L ρ τ) (dualVec ρ τ (m + 1) x) m - dualVec ρ τ (m + 1) x m ^ 2 = 0 →
      ∀ k ≤ m, dualVec ρ τ (m + 1) x k = 0) :
    0 < F L ρ τ (m + 1) x := by
  have hpd := primal_dual L ρ hL hρ τ hτ0 hw m x
  set c := dualVec ρ τ (m + 1) x
  set Q := P ρ (lam L ρ τ) c m - c m ^ 2
  rcases lt_or_eq_of_le hQ with hQpos | hQz
  · have : 0 ≤ ∑ j ∈ range (m + 1), (L * S (m + 1) x j - (c j - c (j + 1))) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have : 0 < L * F L ρ τ (m + 1) x := by linarith
    exact pos_of_mul_pos_right this hL.le
  · have hc := hQ0 hQz.symm
    have hcm1 : c (m + 1) = 0 := by simp [c, dualVec]
    have hv : ∀ j ∈ range (m + 1), (L * S (m + 1) x j - (c j - c (j + 1))) ^ 2
        = (L * S (m + 1) x j) ^ 2 := by
      intro j hj
      have hj' := mem_range.1 hj
      have h1 : c j = 0 := hc j (by omega)
      have h2 : c (j + 1) = 0 := by
        rcases Nat.lt_or_ge (j + 1) (m + 1) with h | h
        · exact hc (j + 1) (by omega)
        · have : j + 1 = m + 1 := by omega
          rw [this]; exact hcm1
      rw [h1, h2]; ring
    rw [Finset.sum_congr rfl hv, ← hQz] at hpd
    obtain ⟨k, hk, hxk⟩ := hx
    have hS : ∃ j < m + 1, S (m + 1) x j ≠ 0 := by
      by_contra h
      push Not at h
      exact hxk (x_eq_zero_of_S (m + 1) x h k hk)
    obtain ⟨j, hj, hSj⟩ := hS
    have hpos : 0 < ∑ j ∈ range (m + 1), (L * S (m + 1) x j) ^ 2 := by
      apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
      exact ⟨j, mem_range.2 hj, by positivity⟩
    have : 0 < L * F L ρ τ (m + 1) x := by linarith
    exact pos_of_mul_pos_right this hL.le

/-- Hypotheses of the abstract theorem: a uniform lower bound `λ_lo` on all `λ_k` that passes the
2×2 step with floor `γ` and positive interior pivot. -/
structure PivotCert (L ρ : ℝ) (τ : ℕ → ℝ) (γ lamLo : ℝ) : Prop where
  hL : 0 < L
  hρ : 0 < ρ
  hτ0 : τ 0 = 0
  hw : ∀ k, 0 < w ρ τ (k + 1)
  hlam : ∀ k, lamLo ≤ lam L ρ τ (k + 1)
  hstep : StepOK γ ρ lamLo
  hpiv : 0 < γ + lamLo * ρ ^ 2 - 1

lemma PivotCert.pivot {L ρ : ℝ} {τ : ℕ → ℝ} {γ lamLo : ℝ} (h : PivotCert L ρ τ γ lamLo)
    (c : ℕ → ℝ) (hc0 : c 0 = 0) :
    ∀ m, γ * c m ^ 2 ≤ P ρ (lam L ρ τ) c m ∧
      (c m = 0 → P ρ (lam L ρ τ) c m = 0 → ∀ k ≤ m, c k = 0) := by
  apply P_pivot _ _ c hc0
  · intro k; exact h.hstep.mono (h.hlam k)
  · intro k
    have := h.hlam k
    have : lamLo * ρ ^ 2 ≤ lam L ρ τ (k + 1) * ρ ^ 2 :=
      mul_le_mul_of_nonneg_right this (sq_nonneg _)
    linarith [h.hpiv]

lemma dualVec_zero (ρ : ℝ) (τ : ℕ → ℝ) (n : ℕ) (x : ℕ → ℝ) (hn : 0 < n) :
    dualVec ρ τ n x 0 = 0 := by
  simp [dualVec, hn, U]

/-- **Abstract theorem A.** With a pivot certificate whose floor is `γ > 1`, the form of `C₀ n`
is positive definite for every `n`. -/
theorem F_pos {L ρ : ℝ} {τ : ℕ → ℝ} {γ lamLo : ℝ} (h : PivotCert L ρ τ γ lamLo) (hγ : 1 < γ)
    (n : ℕ) (x : ℕ → ℝ) (hx : ∃ k < n, x k ≠ 0) : 0 < F L ρ τ n x := by
  obtain ⟨k, hk, _⟩ := hx
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set c := dualVec ρ τ (m + 1) x
  have hpiv := h.pivot c (dualVec_zero ρ τ (m + 1) x (by omega)) m
  apply F_pos_of_dual L ρ h.hL h.hρ τ h.hτ0 h.hw m x ⟨k, hk, by assumption⟩
  · nlinarith [hpiv.1, sq_nonneg (c m)]
  · intro hQ
    have hQ' : P ρ (lam L ρ τ) c m - c m ^ 2 = 0 := hQ
    have hcm : c m = 0 := by
      have : (γ - 1) * c m ^ 2 ≤ 0 := by nlinarith [hpiv.1]
      have h2 : c m ^ 2 ≤ 0 := by
        by_contra hc; push Not at hc; nlinarith
      exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h2 (sq_nonneg _))
    have hP : P ρ (lam L ρ τ) c m = 0 := by rw [hcm] at hQ'; linarith
    exact hpiv.2 hcm hP

/-- **Abstract theorem B (codimension one).** With a pivot certificate of any floor `γ`, the form of
`C₀ (m+1)` is positive on every nonzero `x` in the hyperplane `c_m(x) = 0`. -/
theorem F_pos_on_hyperplane {L ρ : ℝ} {τ : ℕ → ℝ} {γ lamLo : ℝ} (h : PivotCert L ρ τ γ lamLo)
    (m : ℕ) (x : ℕ → ℝ) (hx : ∃ k < m + 1, x k ≠ 0) (hc : dualVec ρ τ (m + 1) x m = 0) :
    0 < F L ρ τ (m + 1) x := by
  set c := dualVec ρ τ (m + 1) x
  have hpiv := h.pivot c (dualVec_zero ρ τ (m + 1) x (by omega)) m
  apply F_pos_of_dual L ρ h.hL h.hρ τ h.hτ0 h.hw m x hx
  · show 0 ≤ P ρ (lam L ρ τ) c m - c m ^ 2
    have := hpiv.1; rw [hc] at this ⊢; linarith
  · intro hQ
    have hQ' : P ρ (lam L ρ τ) c m - c m ^ 2 = 0 := hQ
    rw [hc] at hQ'
    exact hpiv.2 hc (by linarith)

end CarryFlatModel
