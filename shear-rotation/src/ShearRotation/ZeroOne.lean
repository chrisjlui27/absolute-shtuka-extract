import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Group.Abs

/-!
# Ergodic actions give Dirac laws, and rotations kill Dirac laws

If the stabiliser of a profile acts on the continuous geometry `W = ⊗ K^{q_n}` by permuting
patterns, every invariant subspace `U` is, for each finite stage, within rank distance `2/|Ω_J|` of
a subspace of the tail factor. A tail subspace is independent of any finite-stage subspace, so
`dim U` is within any `ε > 0` of `(dim U)²` (`zero_or_one_of_near_square`). So every step of an
invariant filtration has dimension `0` or `1`, and the filtration has a Dirac law `δ_m`. A
rotation `x ↦ c₀x ⊕ c₁x` with `c₀, c₁ > 0` then needs `c₀ m + c₁ m = m`, so `m = 0`
(`dirac_rotation`), and the norm is `0`, against `‖F(bit)‖² = log 2`.

Both lemmas are stated over any ordered field; dimensions and jumps are real numbers.
-/

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A dimension `d ∈ [0,1]` with `|d - d²| ≤ ε` for every `ε > 0` is `0` or `1`. -/
theorem zero_or_one_of_near_square (d : R) (near : ∀ ε > 0, |d - d ^ 2| ≤ ε) :
    d = 0 ∨ d = 1 := by
  have h : d - d ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < |d - d ^ 2| := abs_pos.mpr hne
    have := near (|d - d ^ 2| / 2) (by positivity)
    linarith
  have : d * (1 - d) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linarith)

/-- A Dirac law `δ_m` that is stable under one genuine rotation sits at `0`. -/
theorem dirac_rotation (m c₀ c₁ : R) (h₀ : 0 < c₀) (h₁ : 0 < c₁) (hc : c₀ ^ 2 + c₁ ^ 2 = 1)
    (stable : c₀ * m + c₁ * m = m) : m = 0 := by
  have hsum : 1 < c₀ + c₁ := by nlinarith [mul_pos h₀ h₁]
  have : (c₀ + c₁ - 1) * m = 0 := by linear_combination stable
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact h
