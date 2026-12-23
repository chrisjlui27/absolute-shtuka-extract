import IntegerPoints.Prelude
import Mathlib.Analysis.Real.Sqrt

/-!
# The Hölder obstruction for placed per-cut functionals

A *placed per-cut functional* multiplies, over the cuts `B` of the sites by lines, a weighted
power of an invariant `φ_B` of the flattening across `B`: a rank, a rank mod `p`, an `ε`-weighted
Smith count `∑ ε ^ v_p(d_i)`, or a real approximate rank. Each such `φ_B` is additive under `⊕`
(Smith forms of a block-diagonal matrix are the union). This is how the `{2, ∞}` parity rank
lemma, or any per-cut integer linear algebra, gets "placed in the plane" with Crofton weights,
and it does give a Euclidean wire metric.

It is never a spectral point once two cuts carry weight: the geometric mean of two additive
functionals is strictly super-additive on any pair `T, S` whose two cut-values are not
proportional. We prove the equal-weight case. With weights `w, 1 - w` the same holds by strict
Hölder (numerics in `research/integer-curved-point/checks.py`).
-/

namespace IntegerPoints

/-- `√(ab) + √(cd) < √((a + c)(b + d))` when `ad ≠ bc`: the equal-weight geometric mean of two
additive functionals is strictly super-additive on non-proportional pairs. -/
theorem geomMean_strict_superadditive {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hne : a * d ≠ b * c) :
    Real.sqrt (a * b) + Real.sqrt (c * d) < Real.sqrt ((a + c) * (b + d)) := by
  have hx := Real.sq_sqrt (mul_nonneg ha hb)
  have hy := Real.sq_sqrt (mul_nonneg hc hd)
  have hs := Real.sq_sqrt (mul_nonneg ha hd)
  have ht := Real.sq_sqrt (mul_nonneg hb hc)
  have hxy : Real.sqrt (a * b) * Real.sqrt (c * d) = Real.sqrt (a * d) * Real.sqrt (b * c) := by
    rw [← Real.sqrt_mul (mul_nonneg ha hb), ← Real.sqrt_mul (mul_nonneg ha hd)]
    congr 1; ring
  have hst : Real.sqrt (a * d) ≠ Real.sqrt (b * c) := by
    intro h; apply hne; rw [← hs, ← ht, h]
  have hlt : (Real.sqrt (a * b) + Real.sqrt (c * d)) ^ 2 < (a + c) * (b + d) := by
    have hpos : 0 < (Real.sqrt (a * d) - Real.sqrt (b * c)) ^ 2 := by
      have : Real.sqrt (a * d) - Real.sqrt (b * c) ≠ 0 := sub_ne_zero.mpr hst
      positivity
    nlinarith [hx, hy, hs, ht, hxy, hpos]
  have hL : 0 ≤ Real.sqrt (a * b) + Real.sqrt (c * d) := by positivity
  calc Real.sqrt (a * b) + Real.sqrt (c * d)
      = Real.sqrt ((Real.sqrt (a * b) + Real.sqrt (c * d)) ^ 2) := (Real.sqrt_sq hL).symm
    _ < Real.sqrt ((a + c) * (b + d)) :=
        Real.sqrt_lt_sqrt (by positivity) hlt

/-- **No-go.** Let `φ₁ φ₂` be additive, nonnegative functionals on any type with a binary
operation `⊕` (e.g. the cut invariants of two crossing cuts). If `F = √(φ₁ φ₂)` is additive
on `T, S`, then `φ₁ T * φ₂ S = φ₂ T * φ₁ S`. So a two-cut placed functional is additive only on
pairs that the two cuts see in the same proportion; the wire pair `AB, CD` of a square is not
such a pair (cut `{A}` sees `2 : 1`, cut `AB|CD` sees `1 : 1`). -/
theorem additive_forces_proportional {X : Type*} (add : X → X → X) (φ₁ φ₂ : X → ℝ)
    (h₁ : ∀ T S, φ₁ (add T S) = φ₁ T + φ₁ S) (h₂ : ∀ T S, φ₂ (add T S) = φ₂ T + φ₂ S)
    (n₁ : ∀ T, 0 ≤ φ₁ T) (n₂ : ∀ T, 0 ≤ φ₂ T) (T S : X)
    (hadd : Real.sqrt (φ₁ (add T S) * φ₂ (add T S)) =
      Real.sqrt (φ₁ T * φ₂ T) + Real.sqrt (φ₁ S * φ₂ S)) :
    φ₁ T * φ₂ S = φ₂ T * φ₁ S := by
  by_contra hne
  have := geomMean_strict_superadditive (n₁ T) (n₂ T) (n₁ S) (n₂ S) hne
  rw [h₁, h₂] at hadd
  linarith

end IntegerPoints
