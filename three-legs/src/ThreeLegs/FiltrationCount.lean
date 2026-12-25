import Mathlib

/-!
# Tensor value against filtration count: the algebraic sources of the discrepancy

Clause 7 has two readings. R1 (tensor value) sees the block structure of the group algebra
`k[ℤ/N]` over `𝔽̄_p`, so it depends only on `v_p(N)`. R2 (the three-point `frobeniusLimit`,
equivalently Han's syzygy gap of `x^N, y^N, (x+y)^N`) is a degree count on `P¹`. They disagree in
both directions; this file proves the algebra behind each direction.

* `frobenius_graph_syzygy`: in characteristic `p`, for `q = p^k` and `j ≤ q`,
  `x^j · x^(q-j) + y^j · y^(q-j) = (x+y)^j · (x+y)^(q-j)`. With `N = q - j` this is a syzygy of
  `x^N, y^N, (x+y)^N` of low degree (the Frobenius graph), which forces R2's gap to be at least
  `3N - 2q` even when `p ∤ N`, where R1 is flat (`separable_X_pow_sub_one` in `GroupAlgebra`).
* `squares_independent`: if `2 ≠ 0`, then `x², y², (x+y)²` are linearly independent; this is the
  base case of R2's gap `0` at `N = 2q` (`p` odd), after Frobenius pullback (hand step, memo).
* `X_pow_two_q_sub_one`: in characteristic `p`, `X^(2q) - 1 = (X² - 1)^q`, so for `p` odd the group
  algebra of `ℤ/2q` has two blocks of length `q` and R1 pays the loss `D_q > 0` there.
-/

namespace ThreeLegs

section Syzygy

variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- The Frobenius-graph syzygy: for `q = p^k` and `j ≤ q`,
`x^j * x^(q-j) + y^j * y^(q-j) = (x+y)^j * (x+y)^(q-j)`. -/
theorem frobenius_graph_syzygy (k j : ℕ) (hj : j ≤ p ^ k) (x y : R) :
    x ^ j * x ^ (p ^ k - j) + y ^ j * y ^ (p ^ k - j) =
      (x + y) ^ j * (x + y) ^ (p ^ k - j) := by
  simp only [← pow_add, Nat.add_sub_cancel' hj]
  rw [add_pow_char_pow]

/-- At `N = 2q`: `X^(2q) - 1 = (X^2 - 1)^q` in characteristic `p`. -/
theorem X_pow_two_q_sub_one (k : ℕ) :
    (Polynomial.X : Polynomial R) ^ (2 * p ^ k) - 1 = (Polynomial.X ^ 2 - 1) ^ (p ^ k) := by
  rw [sub_pow_char_pow, one_pow, ← pow_mul]

end Syzygy

section Squares

variable {K : Type*} [Field K]

open MvPolynomial in
/-- If `2 ≠ 0`, then `x², y², (x+y)²` are linearly independent in `K[x, y]`. -/
theorem squares_independent (h2 : (2 : K) ≠ 0) (a b c : K)
    (h : C a * X 0 ^ 2 + C b * X 1 ^ 2 + C c * (X 0 + X 1) ^ 2 = (0 : MvPolynomial (Fin 2) K)) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have e : ∀ v : Fin 2 → K, a * v 0 ^ 2 + b * v 1 ^ 2 + c * (v 0 + v 1) ^ 2 = 0 := by
    intro v
    have := congrArg (MvPolynomial.eval v) h
    simpa using this
  have h10 := e ![1, 0]
  have h01 := e ![0, 1]
  have h11 := e ![1, 1]
  simp at h10 h01 h11
  have hc : 2 * c = 0 := by linear_combination h11 - h10 - h01
  have hc' : c = 0 := by
    rcases mul_eq_zero.mp hc with h | h
    · exact absurd h h2
    · exact h
  refine ⟨?_, ?_, hc'⟩
  · linear_combination h10 - hc'
  · linear_combination h01 - hc'

end Squares

end ThreeLegs
