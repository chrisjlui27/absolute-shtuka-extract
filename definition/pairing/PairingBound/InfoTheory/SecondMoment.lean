import Lib.Entropy.Basic

/-!
# Second moments on a product with the uniform law

On `I → A` with the uniform law the coordinates are independent. This file proves the two facts the
coding lemma needs: a sum `∑ₖ fₖ(xₖ)` of centred functions of distinct coordinates has second moment
`∑ₖ 𝔼 fₖ²` (`expect_sq_sum`), and Chebyshev's inequality for it (`prob_le_of_expect_sq`). The first
gives the second-moment colouring lemma (`Colouring`), the second the typicality of `n` copies
(`Typical`).
-/

open Function Finset Real Discrete
open scoped BigOperators

namespace PairingBound

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]

/-- One coordinate of a uniform point of `I → A` is uniform. -/
theorem expect_eval (i : I) (g : A → ℝ) : 𝔼 x : I → A, g (x i) = 𝔼 a, g a :=
  (isBalanced_eval (α := fun _ : I => A) i).expect_comp g

/-- Two distinct coordinates of a uniform point of `I → A` are independent. -/
theorem expect_eval_mul_eval {i j : I} (hij : i ≠ j) (g h : A → ℝ) :
    𝔼 x : I → A, g (x i) * h (x j) = (𝔼 a, g a) * 𝔼 a, h a := by
  have inj : Injective ![i, j] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have hb := isBalanced_restrict (α := fun _ : I => A) inj
  have key := hb.expect_comp (fun p : Fin 2 → A => g (p 0) * h (p 1))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at key
  rw [key]
  have e := Fintype.expect_equiv (piFinTwoEquiv fun _ => A)
    (fun p : Fin 2 → A => g (p 0) * h (p 1)) (fun q : A × A => g q.1 * h q.2) fun _ => rfl
  rw [e, ← univ_product_univ, expect_product' univ univ fun a b => g a * h b]
  simp only [← mul_expect, ← expect_mul]

/-- **Second moment of a sum of independent centred terms.** -/
theorem expect_sq_sum (f : I → A → ℝ) (hf : ∀ k, 𝔼 a, f k a = 0) :
    𝔼 x : I → A, (∑ k, f k (x k)) ^ 2 = ∑ k, 𝔼 a, f k a ^ 2 := by
  classical
  simp_rw [sq, sum_mul_sum, expect_sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_eq_single k]
  · exact expect_eval k fun a => f k a * f k a
  · intro l _ hlk
    rw [expect_eval_mul_eval (Ne.symm hlk), hf k, zero_mul]
  · simp

/-- **Chebyshev's inequality** for the uniform law on a finite set. -/
theorem prob_le_of_expect_sq {Ω : Type} [Fintype Ω] (g : Ω → ℝ) {t : ℝ} (ht : 0 < t) :
    (univ : Finset Ω).prob (fun x => t ≤ |g x|) ≤ (𝔼 x, g x ^ 2) / t ^ 2 := by
  classical
  rw [le_div_iff₀ (by positivity), prob_eq_expect, expect_mul]
  refine expect_le_expect fun x _ => ?_
  split_ifs with h
  · nlinarith [sq_abs (g x), abs_nonneg (g x)]
  · simp [sq_nonneg]

/-- `𝔼 |g| ≤ √(𝔼 g²)`. -/
theorem expect_abs_le_sqrt {Ω : Type} [Fintype Ω] (g : Ω → ℝ) :
    𝔼 x, |g x| ≤ √(𝔼 x, g x ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  have := expect_mul_sq_le_sq_mul_sq (univ : Finset Ω) (fun x => |g x|) fun _ => 1
  simp only [mul_one, one_pow, sq_abs] at this
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · simp
  · rwa [expect_const univ_nonempty, mul_one] at this

end PairingBound
