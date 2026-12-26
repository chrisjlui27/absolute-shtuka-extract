import Mathlib

/-!
# SemilocalTrace: log-embedding of the S-unit λ = a/c

For coprime positive naturals `a, c`, the S-unit `λ = a/c` (S = ∞ ∪ primes of `ac`) has
log-embedding coordinates `ℓ_∞ = log a - log c`, `ℓ_p = -(v_p a - v_p c) log p`.
We prove: the coordinates sum to 0 (product formula) and their ℓ¹ norm is
`2 log (max a c)` (= 2 h(λ)).
-/

open Real Finset

namespace SemilocalTrace

/-- `Σ_{p | n} v_p(n) log p = log n`. -/
theorem sum_factorization_log (n : ℕ) (hn : n ≠ 0) :
    ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p = Real.log n := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have := Nat.prime_of_mem_primeFactors hp
    exact_mod_cast pow_ne_zero _ this.ne_zero

/-- finite coordinates of the log-embedding of a/c at p. -/
noncomputable def ell (a c p : ℕ) : ℝ :=
  -(((a.factorization p : ℤ) - (c.factorization p : ℤ) : ℤ) : ℝ) * Real.log p

/-- archimedean coordinate. -/
noncomputable def ellInf (a c : ℕ) : ℝ := Real.log a - Real.log c

lemma sum_over_ac_eq (a c : ℕ) (_ha : a ≠ 0) (_hc : c ≠ 0) (f : ℕ → ℝ) (n : ℕ) (_hn : n ≠ 0)
    (hsub : n.primeFactors ⊆ (a * c).primeFactors) :
    ∑ p ∈ (a * c).primeFactors, (n.factorization p : ℝ) * f p
      = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * f p := by
  symm
  apply Finset.sum_subset hsub
  intro p _ hp
  have : n.factorization p = 0 := by
    rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp
  simp [this]

lemma sum_ac (a c : ℕ) (ha : a ≠ 0) (hc : c ≠ 0) (n : ℕ) (hn : n = a ∨ n = c) :
    ∑ p ∈ (a * c).primeFactors, (n.factorization p : ℝ) * Real.log p = Real.log n := by
  have hn0 : n ≠ 0 := by rcases hn with rfl | rfl <;> assumption
  rw [sum_over_ac_eq a c ha hc _ n hn0, sum_factorization_log n hn0]
  rcases hn with rfl | rfl
  · exact Nat.primeFactors_mono (dvd_mul_right _ _) (mul_ne_zero ha hc)
  · exact Nat.primeFactors_mono (dvd_mul_left _ _) (mul_ne_zero ha hc)

/-- Product formula for λ = a/c: Σ_{v ∈ S} log|λ|_v = 0. -/
theorem product_formula (a c : ℕ) (ha : a ≠ 0) (hc : c ≠ 0) :
    ellInf a c + ∑ p ∈ (a * c).primeFactors, ell a c p = 0 := by
  have h1 := sum_ac a c ha hc a (Or.inl rfl)
  have h2 := sum_ac a c ha hc c (Or.inr rfl)
  unfold ell ellInf
  have : ∑ p ∈ (a * c).primeFactors,
      -(((a.factorization p : ℤ) - (c.factorization p : ℤ) : ℤ) : ℝ) * Real.log p
      = -(∑ p ∈ (a * c).primeFactors, (a.factorization p : ℝ) * Real.log p)
        + ∑ p ∈ (a * c).primeFactors, (c.factorization p : ℝ) * Real.log p := by
    rw [neg_eq_neg_one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    push_cast; ring
  rw [this, h1, h2]; ring

/-- ℓ¹ norm of the log-embedding: Σ_{v∈S} |log|λ|_v| = 2 log max(a,c) = 2 h(a/c), a, c coprime. -/
theorem l1_norm (a c : ℕ) (ha : a ≠ 0) (hc : c ≠ 0) (hcop : Nat.Coprime a c) :
    |ellInf a c| + ∑ p ∈ (a * c).primeFactors, |ell a c p| = 2 * Real.log (max a c) := by
  have h1 := sum_ac a c ha hc a (Or.inl rfl)
  have h2 := sum_ac a c ha hc c (Or.inr rfl)
  have key : ∀ p ∈ (a * c).primeFactors, |ell a c p|
      = (a.factorization p : ℝ) * Real.log p + (c.factorization p : ℝ) * Real.log p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hdis : a.factorization p = 0 ∨ c.factorization p = 0 := by
      by_contra h
      push Not at h
      have ha' : p ∣ a := (hpp.dvd_iff_one_le_factorization ha).2 (Nat.one_le_iff_ne_zero.2 h.1)
      have hc' : p ∣ c := (hpp.dvd_iff_one_le_factorization hc).2 (Nat.one_le_iff_ne_zero.2 h.2)
      have : p ∣ 1 := hcop ▸ Nat.dvd_gcd ha' hc'
      exact hpp.one_lt.ne' (Nat.dvd_one.1 this)
    unfold ell
    rcases hdis with h | h
    · rw [h]; push_cast
      rw [abs_of_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) (c.factorization p)])]; ring
    · rw [h]; push_cast
      rw [abs_of_nonpos (by nlinarith [Nat.cast_nonneg (α := ℝ) (a.factorization p)])]; ring
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, h1, h2]
  unfold ellInf
  rcases le_total a c with hac | hac
  · rw [show (max (a:ℝ) c) = c from max_eq_right (by exact_mod_cast hac)]
    have : Real.log a ≤ Real.log c :=
      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero ha) (by exact_mod_cast hac)
    rw [abs_of_nonpos (by linarith)]; ring
  · rw [show (max (a:ℝ) c) = a from max_eq_left (by exact_mod_cast hac)]
    have : Real.log c ≤ Real.log a :=
      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hc) (by exact_mod_cast hac)
    rw [abs_of_nonneg (by linarith)]; ring

end SemilocalTrace

#print axioms SemilocalTrace.product_formula
#print axioms SemilocalTrace.l1_norm
