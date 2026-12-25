import Mathlib

/-!
# The value at the own prime is a maximum entropy (Gibbs)

The asymptotic subrank of the truncated polynomial tensor `k[Y]/(Y^N)` is
`θ_N = min_{0<x<1} (1 + x + … + x^(N-1)) / x^((N-1)/3)` (Kleinberg–Sawin–Speyer, Norin, Pebody;
upper bound by Tao's slice rank). This file proves the information-theoretic half of the identity
`log θ_N = max {H(P) : P a law on {0, …, N-1} with mean (N-1)/3}`:

* `entropy_le_gibbs`: every law `P` on `{0, …, N-1}` and every `x > 0` satisfy
  `H(P) ≤ log (∑ xⁱ) - (∑ i Pᵢ) log x` (Gibbs' inequality). Taking `P` of mean `(N-1)/3` and
  minimising over `x` gives `H(P) ≤ log θ_N`.
* `entropy_gibbs`: the Gibbs law `qᵢ = xⁱ / ∑ xʲ` attains it, so the minimum over `x` is the
  maximum entropy once the mean of the Gibbs law is `(N-1)/3` (which happens for one `x` in `(0,1)`
  by continuity; not formalised here).

The deficit `D_N = log N - log θ_N` is therefore `KL(Gibbs ‖ uniform)`.
-/

open Finset Real

namespace ThreeLegs

/-- Shannon entropy (nats) of a weight vector on `Fin N`. -/
noncomputable def entropy {N : ℕ} (P : Fin N → ℝ) : ℝ := -∑ i, P i * log (P i)

/-- Mean of the position under `P`. -/
noncomputable def mean {N : ℕ} (P : Fin N → ℝ) : ℝ := ∑ i : Fin N, ((i : ℕ) : ℝ) * P i

/-- The Gibbs partition function `∑_{i<N} xⁱ`. -/
noncomputable def partition (N : ℕ) (x : ℝ) : ℝ := ∑ i : Fin N, x ^ (i : ℕ)

theorem partition_pos {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : 0 < x) : 0 < partition N x :=
  Finset.sum_pos (fun _ _ => pow_pos hx _) ⟨⟨0, hN⟩, mem_univ _⟩

/-- **Gibbs' inequality.** For a probability vector `P` on `{0, …, N-1}` and `x > 0`,
`H(P) ≤ log (∑ xⁱ) - mean(P) · log x`. -/
theorem entropy_le_gibbs {N : ℕ} (hN : 0 < N) {P : Fin N → ℝ} (hP : ∀ i, 0 ≤ P i)
    (hsum : ∑ i, P i = 1) {x : ℝ} (hx : 0 < x) :
    entropy P ≤ log (partition N x) - mean P * log x := by
  set Z := partition N x
  have hZ : 0 < Z := partition_pos hN hx
  set q : Fin N → ℝ := fun i => x ^ (i : ℕ) / Z
  have hq : ∀ i, 0 < q i := fun _ => div_pos (pow_pos hx _) hZ
  have hqsum : ∑ i, q i = 1 := by
    simp only [q, ← Finset.sum_div]; exact div_self hZ.ne'
  -- termwise: P log q - P log P ≤ q - P
  have term : ∀ i, P i * log (q i) - P i * log (P i) ≤ q i - P i := by
    intro i
    rcases (hP i).lt_or_eq with h | h
    · have := Real.log_le_sub_one_of_pos (div_pos (hq i) h)
      rw [Real.log_div (hq i).ne' h.ne'] at this
      have := mul_le_mul_of_nonneg_left this h.le
      calc P i * log (q i) - P i * log (P i) = P i * (log (q i) - log (P i)) := by ring
        _ ≤ P i * (q i / P i - 1) := this
        _ = q i - P i := by field_simp
    · rw [← h]; simp [(hq i).le]
  have hsumterm : ∑ i, (P i * log (q i) - P i * log (P i)) ≤ 0 := by
    calc _ ≤ ∑ i, (q i - P i) := Finset.sum_le_sum fun i _ => term i
      _ = 0 := by rw [Finset.sum_sub_distrib, hqsum, hsum, sub_self]
  have hlogq : ∀ i : Fin N, log (q i) = ((i : ℕ) : ℝ) * log x - log Z := fun i => by
    rw [Real.log_div (pow_pos hx _).ne' hZ.ne', Real.log_pow]
  have hcross : ∑ i, P i * log (q i) = mean P * log x - log Z := by
    calc ∑ i, P i * log (q i) = ∑ i : Fin N, (((i : ℕ) : ℝ) * P i * log x - P i * log Z) :=
          Finset.sum_congr rfl fun i _ => by rw [hlogq]; ring
      _ = mean P * log x - log Z := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hsum, one_mul]; rfl
  rw [Finset.sum_sub_distrib, hcross] at hsumterm
  unfold entropy
  linarith

/-- The Gibbs law `qᵢ = xⁱ / ∑ xʲ` attains Gibbs' bound. -/
theorem entropy_gibbs {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : 0 < x) :
    entropy (fun i : Fin N => x ^ (i : ℕ) / partition N x) =
      log (partition N x) - mean (fun i : Fin N => x ^ (i : ℕ) / partition N x) * log x := by
  set Z := partition N x
  have hZ : 0 < Z := partition_pos hN hx
  have hqsum : ∑ i : Fin N, x ^ (i : ℕ) / Z = 1 := by
    rw [← Finset.sum_div]; exact div_self hZ.ne'
  have hlogq : ∀ i : Fin N, log (x ^ (i : ℕ) / Z) = (i : ℕ) * log x - log Z := fun i => by
    rw [Real.log_div (pow_pos hx _).ne' hZ.ne', Real.log_pow]
  unfold entropy mean
  simp only [hlogq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hqsum, one_mul]
  have : ∑ i : Fin N, x ^ (i : ℕ) / Z * ((i : ℕ) * log x) =
      (∑ i : Fin N, ((i : ℕ) : ℝ) * (x ^ (i : ℕ) / Z)) * log x := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; ring

/-- **The two-point case exactly.** For `N = 2` (the tensor `k[Y]/(Y²)`, the group `ℤ/2` at the
place `2`), every law on `{0, 1}` with mean `1/3` has entropy at most `log (3 / 2^(2/3))`, and the
law `(2/3, 1/3)` attains it. So `θ₂ = 3 · 2^(-2/3)` and `D₂ = log 2 - log θ₂ = log (2^(5/3) / 3)`. -/
theorem entropy_two_le {P : Fin 2 → ℝ} (hP : ∀ i, 0 ≤ P i) (hsum : ∑ i, P i = 1)
    (hmean : mean P = 1 / 3) : entropy P ≤ log (3 / 2) + (1 / 3) * log 2 := by
  have h := entropy_le_gibbs (by norm_num) hP hsum (x := 1 / 2) (by norm_num)
  have hZ : partition 2 (1 / 2) = 3 / 2 := by
    simp [partition, Fin.sum_univ_two]; norm_num
  rw [hZ, hmean] at h
  have : log (1 / 2 : ℝ) = -log 2 := by rw [one_div, Real.log_inv]
  rw [this] at h
  linarith

end ThreeLegs
