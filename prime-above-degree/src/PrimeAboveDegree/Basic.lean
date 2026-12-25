import Mathlib

/-!
# Prime above the degree: the abc criterion's `k < p` and the GRH code's factorial loss

The abc proof (release, `DerivativeIdealElimination.PderivEqZero.pDivisibility`) uses the fact that in
characteristic `p` a polynomial killed by `∂/∂y` has all its `y`-exponents divisible by `p`, and it picks
`p` above every degree in sight (`k < p` in `IntegerPrimeVanishingCriterion`, `eliminantDegree < p` in the
elimination), so the kernel of `∂` is only the constants.

The November GRH rewrite (`lsernau/grh-lean`, `New/Congruences/Lifting/CupProductBound.lean`,
`mem_liftIdeal_zero_of_mem_liftIdeal_one_letterFrob`) lowers `z ^ (n + 1)` to `z ^ n` with a Galois
derivation at the cost of `p ^ v_p(n + 1)`, so lowering from `z ^ n` to `z ^ 0` costs `v_p(n!)`, and then
descends by Frobenius for free. Its local loss `crystallineLoss` is a `v_ℓ` of factorials.

This file proves that the two "lossless" conditions are the same condition, `n < p`:
* `derivative_kernel_trivial_iff`: on polynomials of degree `≤ n` over a field of characteristic `p`,
  `∂` has only constants in its kernel iff `n < p`;
* `lowering_cost_eq`: the step costs `v_p(j)`, `j = 1, …, n`, add up to `v_p(n!)`;
* `lowering_cost_zero_iff`: `v_p(n!) = 0` iff `n < p`;
* `lossless_iff`: the three conditions agree.

It also records the one-step gap to the Fontaine–Laffaille-type condition of the GRH cokernel lemma
(`killsCokernel_zero_zero_of_small_jumps`, hypothesis `e * ω ≤ p - 2`): that lemma's arithmetic step is
`(p - 1) * a ≤ e * ω → a = 0`, which holds for all `a` iff `e * ω < p - 1` (`fl_step_iff`), one less
than the factorial threshold `ω < p` (`fl_range_strictly_inside`).
-/

namespace PrimeAboveDegree

open Polynomial

section Derivative

variable {K : Type*} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

/-- The release's `pDivisibility`, one variable: if `∂f = 0` in characteristic `p`, every exponent
that occurs in `f` is divisible by `p`. -/
theorem dvd_of_derivative_eq_zero {f : K[X]} (h : derivative f = 0) {n : ℕ} (hn : f.coeff n ≠ 0) :
    p ∣ n := by
  rcases n with _ | m
  · exact dvd_zero p
  · have hc := congrArg (fun g => g.coeff m) h
    simp only [coeff_derivative, coeff_zero] at hc
    have hcast : ((m : K) + 1) = 0 := (mul_eq_zero.1 hc).resolve_left hn
    have : ((m + 1 : ℕ) : K) = 0 := by exact_mod_cast hcast
    exact (CharP.cast_eq_zero_iff K p _).1 this

/-- Below `p` the kernel of `∂` is the constants. -/
theorem eq_C_of_derivative_eq_zero {f : K[X]} (hdeg : f.natDegree < p) (h : derivative f = 0) :
    f = C (f.coeff 0) := by
  ext n
  rcases n with _ | m
  · simp
  · rw [coeff_C]
    simp only [Nat.succ_ne_zero, if_false]
    by_contra hne
    have hdvd := dvd_of_derivative_eq_zero p h hne
    have hle : m + 1 ≤ f.natDegree := le_natDegree_of_ne_zero hne
    have := Nat.le_of_dvd (Nat.succ_pos m) hdvd
    omega

/-- At degree `p` the kernel grows: `∂(X ^ p) = 0`. -/
theorem derivative_X_pow_self : derivative (X ^ p : K[X]) = 0 := by
  rw [derivative_X_pow]
  simp [CharP.cast_eq_zero]

/-- **abc side.** On polynomials of degree `≤ n`, `∂` has only constants in its kernel iff `n < p`. -/
theorem derivative_kernel_trivial_iff (n : ℕ) :
    (∀ f : K[X], f.natDegree ≤ n → derivative f = 0 → f = C (f.coeff 0)) ↔ n < p := by
  constructor
  · intro H
    by_contra hlt
    push Not at hlt
    have hX := H (X ^ p) (by rw [natDegree_X_pow]; exact hlt) (derivative_X_pow_self p)
    have hc := congrArg (fun g => g.coeff p) hX
    simp only [coeff_X_pow_self, coeff_C, hp.out.ne_zero, if_false] at hc
    exact one_ne_zero hc
  · intro hn f hf h
    exact eq_C_of_derivative_eq_zero p (lt_of_le_of_lt hf hn) h

end Derivative

section Factorial

variable (p : ℕ) [hp : Fact p.Prime]

/-- **GRH side.** Lowering `z ^ n` to `z ^ 0` one step at a time costs `v_p(j)` at step `j`; the total
is `v_p(n!)` (the cost bookkeeping of `mem_liftIdeal_zero_of_mem_liftIdeal_one_letterFrob`). -/
theorem lowering_cost_eq (n : ℕ) :
    ∑ j ∈ Finset.range n, multiplicity p (j + 1) = multiplicity p n.factorial := by
  induction n with
  | zero => simp [multiplicity_one_right]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      Nat.multiplicity_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n)]
    ring

/-- The loss vanishes iff `n < p`. -/
theorem lowering_cost_zero_iff (n : ℕ) : multiplicity p n.factorial = 0 ↔ n < p := by
  rw [Nat.multiplicity_eq_zero_iff]
  constructor
  · rintro (h1 | h0 | hnd)
    · exact absurd h1 hp.out.ne_one
    · exact absurd h0 (Nat.factorial_ne_zero n)
    · by_contra hle
      push Not at hle
      exact hnd ((Nat.Prime.dvd_factorial hp.out).2 hle)
  · intro hn
    right; right
    intro hd
    have := (Nat.Prime.dvd_factorial hp.out).1 hd
    omega

/-- Lowering `z ^ d` by `i` steps costs `v_p(d (d-1) ⋯ (d-i+1))`: the falling factorial is the GRH step
product, and it is also the anti-diagonal entry of the abc elimination matrix for `Q = x₁ ^ d`
(numerics `elim_det.py`). -/
theorem descFactorial_lowering_cost (d i : ℕ) (hi : i ≤ d) :
    multiplicity p (d.descFactorial i) = multiplicity p d.factorial - multiplicity p (d - i).factorial := by
  have h := Nat.factorial_mul_descFactorial hi
  have h1 : multiplicity p ((d - i).factorial * d.descFactorial i) =
      multiplicity p (d - i).factorial + multiplicity p (d.descFactorial i) :=
    Nat.multiplicity_mul (Nat.factorial_ne_zero _) (by
      intro h0; rw [Nat.descFactorial_eq_zero_iff_lt] at h0; omega)
  rw [h] at h1
  omega

/-- **The abc eliminant constant.** The constant of `det[coeff_{x₁^k}(E₀^i x₁^d)]` is
`∏_{i ≤ d} d!/(d-i)!` (numerics); it is prime to `p` iff `d < p`. -/
theorem eliminant_const_coprime_iff (d : ℕ) :
    ¬ p ∣ ∏ i ∈ Finset.range (d + 1), d.descFactorial i ↔ d < p := by
  constructor
  · intro H
    by_contra hle
    push Not at hle
    apply H
    have hd : p ∣ d.descFactorial d := by
      rw [Nat.descFactorial_self]; exact (Nat.Prime.dvd_factorial hp.out).2 hle
    exact hd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_self d)))
  · intro hd hdvd
    obtain ⟨i, hi, hdi⟩ := (Nat.Prime.prime hp.out).exists_mem_finset_dvd hdvd
    have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hfac : d.descFactorial i ∣ d.factorial :=
      ⟨(d - i).factorial, by rw [mul_comm]; exact (Nat.factorial_mul_descFactorial hi').symm⟩
    have := (Nat.Prime.dvd_factorial hp.out).1 (hdi.trans hfac)
    omega

/-- Legendre, as the GRH code uses it: `(p - 1) · v_p(n!) ≤ n`, so the loss is at most `n / (p - 1)`. -/
theorem legendre_bound (n : ℕ) : (p - 1) * multiplicity p n.factorial ≤ n :=
  (Nat.Prime.sub_one_mul_multiplicity_factorial hp.out).trans_le (Nat.sub_le _ _)

end Factorial

/-- **The two lossless conditions are one.** Over a field of characteristic `p`, for every `n`:
`∂` is injective modulo constants on degree `≤ n` ⇔ the GRH lowering cost `v_p(n!)` is zero ⇔ `n < p`. -/
theorem lossless_iff {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ) :
    ((∀ f : K[X], f.natDegree ≤ n → derivative f = 0 → f = C (f.coeff 0)) ↔
      multiplicity p n.factorial = 0) ∧ (multiplicity p n.factorial = 0 ↔ n < p) :=
  ⟨(derivative_kernel_trivial_iff p n).trans (lowering_cost_zero_iff p n).symm,
    lowering_cost_zero_iff p n⟩

/-- The arithmetic step of the GRH cokernel lemma (`killsCokernel_zero_zero_of_small_jumps`):
`(p - 1) * a ≤ w` forces `a = 0` for all `a` iff `w < p - 1`, i.e. `w ≤ p - 2`. -/
theorem fl_step_iff (p w : ℕ) (hp : 2 ≤ p) : (∀ a : ℕ, (p - 1) * a ≤ w → a = 0) ↔ w < p - 1 := by
  constructor
  · intro H
    by_contra hle
    push Not at hle
    have := H 1 (by simpa using hle)
    omega
  · intro hw a ha
    by_contra ha0
    have : p - 1 ≤ (p - 1) * a := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ha0)
    omega

/-- The Fontaine–Laffaille-type range of the GRH lemma sits strictly inside the factorial range:
`w < p - 1 → w < p`, and `w = p - 1` is in the second but not the first. -/
theorem fl_range_strictly_inside (p : ℕ) (hp : 2 ≤ p) :
    (∀ w, w < p - 1 → w < p) ∧ (p - 1 < p ∧ ¬ (p - 1 < p - 1)) :=
  ⟨fun _ h => by omega, by omega, by omega⟩

end PrimeAboveDegree
