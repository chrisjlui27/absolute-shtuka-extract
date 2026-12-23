import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fin.VecNotation

/-!
# Three-bit affine shears force a Fano plane, which needs characteristic 2

On three bits the local permutations contain `GL₃(𝔽₂)`. In a "lines" model the single-bit
profiles of the seven nonzero linear functionals become seven points `p_ℓ`, and for every
two-dimensional span `{ℓ, ℓ', ℓ + ℓ'}` the three points are collinear (their pairwise joins agree,
as in the two-bit model). That is the Fano configuration. In projective coordinates with the frame
`e₁, e₂, e₃` and `p₁₂ = e₁ + α e₂`, `p₁₃ = e₁ + β e₃`, `p₂₃ = e₂ + γ e₃`,
`p₁₂₃ = e₁ + x e₂ + y e₃`, the four remaining collinearities force `2 = 0`.

Collinearity of three points of `P²(K)` is the vanishing of the `3 × 3` determinant of their
coordinate rows (`det3`). The normalisation is the usual one: any four points of the Fano
configuration in general position can be moved to the frame by `PGL₃(K)`, and `β ≠ 0` says that
`p₁₃` is not `e₁`.
-/

variable {K : Type*} [Field K]

/-- The determinant of the `3 × 3` matrix with rows `r`, `s`, `t`. -/
def det3 (r s t : Fin 3 → K) : K :=
  r 0 * (s 1 * t 2 - s 2 * t 1) - r 1 * (s 0 * t 2 - s 2 * t 0) + r 2 * (s 0 * t 1 - s 1 * t 0)

/-- **Fano forces characteristic 2.** If the points `p₁₂, p₁₃, p₂₃` are collinear and `p₁₂₃` lies
on the three lines `e₁ p₂₃`, `e₂ p₁₃`, `e₃ p₁₂`, then `2 = 0` in `K`. -/
theorem fano_two_eq_zero (α β γ x y : K) (hβ : β ≠ 0)
    (h7 : det3 ![1, α, 0] ![1, 0, β] ![0, 1, γ] = 0)
    (h1 : det3 ![1, 0, 0] ![0, 1, γ] ![1, x, y] = 0)
    (h2 : det3 ![0, 1, 0] ![1, 0, β] ![1, x, y] = 0)
    (h3 : det3 ![0, 0, 1] ![1, α, 0] ![1, x, y] = 0) : (2 : K) = 0 := by
  simp [det3] at h7 h1 h2 h3
  -- after `simp`: h1 : y - γ x = 0, h2 : β - y = 0, h3 : x - α = 0, h7 : -β - α γ = 0
  have key : (2 : K) * β = 0 := by linear_combination (exp := 1) (-1 : K) * h7 + h1 + h2 + γ * h3
  rcases mul_eq_zero.mp key with h | h
  · exact h
  · exact absurd h hβ

/-- In characteristic 2 the configuration exists: all parameters equal to `1`. -/
theorem fano_exists_of_two_eq_zero (h : (2 : K) = 0) :
    det3 ![1, 1, 0] ![1, 0, 1] ![0, 1, (1 : K)] = 0 ∧
    det3 ![1, 0, 0] ![0, 1, 1] ![1, 1, (1 : K)] = 0 ∧
    det3 ![0, 1, 0] ![1, 0, 1] ![1, 1, (1 : K)] = 0 ∧
    det3 ![0, 0, 1] ![1, 1, 0] ![1, 1, (1 : K)] = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [det3]
  all_goals linear_combination (exp := 1) (-1 : K) * h
