import Mathlib.Tactic.LinearCombination

/-!
# Tensor copies send three collinear points to a conic

A rotation puts a profile on two independent copies of the sites. In a model whose copies are
tensor factors, the top step of the rotated single-bit filtration of a bit with line `[v] ∈ P¹` is
the diagonal Segre point `[v ⊗ v]`. The two-bit model needs the three bit-lines `a, b, c` of one
block to be collinear (pairwise joins agree). After rotation the three points `a ⊗ a`, `b ⊗ b`,
`c ⊗ c` would have to be collinear too, since the action is by lattice embeddings. They are not:
for pairwise distinct points of `P¹`, over any field, the three tensors are linearly independent,
so they span a plane and not a line.

Coordinates: `v ⊗ v` has entries `v₀v₀, v₀v₁, v₁v₀, v₁v₁`; a linear relation
`λ₁ a⊗a + λ₂ b⊗b + λ₃ c⊗c = 0` is the three equations `h00`, `h01`, `h11` (the entries `01` and
`10` give the same equation). `det2 v w ≠ 0` says `[v] ≠ [w]`.
-/

variable {K : Type*} [Field K]

/-- The `2 × 2` determinant `v₀ w₁ - v₁ w₀`; nonzero iff `[v] ≠ [w]` in `P¹`. -/
def det2 (v w : K × K) : K := v.1 * w.2 - v.2 * w.1

/-- The coefficient of `c ⊗ c` in a linear relation among `a⊗a, b⊗b, c⊗c` vanishes. -/
theorem segre_coeff_eq_zero (a b c : K × K) (l₁ l₂ l₃ : K)
    (hac : det2 a c ≠ 0) (hbc : det2 b c ≠ 0)
    (h00 : l₁ * a.1 * a.1 + l₂ * b.1 * b.1 + l₃ * c.1 * c.1 = 0)
    (h01 : l₁ * a.1 * a.2 + l₂ * b.1 * b.2 + l₃ * c.1 * c.2 = 0)
    (h11 : l₁ * a.2 * a.2 + l₂ * b.2 * b.2 + l₃ * c.2 * c.2 = 0) : l₃ = 0 := by
  -- pair the relation with `w_a ⊗ w_b`, where `w_v = (-v₁, v₀)` kills `v`
  have key : l₃ * (det2 a c * det2 b c) = 0 := by
    unfold det2
    linear_combination (exp := 1) (a.2 * b.2) * h00 + (-(a.2 * b.1) - a.1 * b.2) * h01 +
      (a.1 * b.1) * h11
  rcases mul_eq_zero.mp key with h | h
  · exact h
  · exact absurd h (mul_ne_zero hac hbc)

/-- **No three diagonal Segre points are collinear.** For pairwise distinct `[a], [b], [c]` in
`P¹(K)`, the tensors `a⊗a, b⊗b, c⊗c` are linearly independent. -/
theorem segre_independent (a b c : K × K) (l₁ l₂ l₃ : K)
    (hab : det2 a b ≠ 0) (hac : det2 a c ≠ 0) (hbc : det2 b c ≠ 0)
    (h00 : l₁ * a.1 * a.1 + l₂ * b.1 * b.1 + l₃ * c.1 * c.1 = 0)
    (h01 : l₁ * a.1 * a.2 + l₂ * b.1 * b.2 + l₃ * c.1 * c.2 = 0)
    (h11 : l₁ * a.2 * a.2 + l₂ * b.2 * b.2 + l₃ * c.2 * c.2 = 0) :
    l₁ = 0 ∧ l₂ = 0 ∧ l₃ = 0 := by
  have hba : det2 b a ≠ 0 := by
    intro h; apply hab; unfold det2 at h ⊢; linear_combination (exp := 1) (-1 : K) * h
  have hca : det2 c a ≠ 0 := by
    intro h; apply hac; unfold det2 at h ⊢; linear_combination (exp := 1) (-1 : K) * h
  have hcb : det2 c b ≠ 0 := by
    intro h; apply hbc; unfold det2 at h ⊢; linear_combination (exp := 1) (-1 : K) * h
  refine ⟨?_, ?_, segre_coeff_eq_zero a b c l₁ l₂ l₃ hac hbc h00 h01 h11⟩
  · exact segre_coeff_eq_zero b c a l₂ l₃ l₁ hba hca
      (by linear_combination (exp := 1) h00) (by linear_combination (exp := 1) h01)
      (by linear_combination (exp := 1) h11)
  · exact segre_coeff_eq_zero c a b l₃ l₁ l₂ hcb hab
      (by linear_combination (exp := 1) h00) (by linear_combination (exp := 1) h01)
      (by linear_combination (exp := 1) h11)
