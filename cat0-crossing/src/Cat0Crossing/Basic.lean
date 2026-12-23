import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Flat-sided crossings are not spectral wire metrics

Every spectral point of k-tensors is realized in a complete CAT(0) space, with wire
prices equal to distances (OpenAI, Nov 24 2026, as used in Zhou arXiv 2611.38525,
Thm 3.15). CAT(0) spaces are uniquely geodesic, so two points on a geodesic from `x`
to `z` are at distance `|d(x,y) - d(x,y')|`. We call this `SegmentRigid`.

* `segmentRigid_of_strictConvex`: strictly convex real normed spaces are segment-rigid
  (CAT(0) spaces are too, classically; CAT(0) is not in Mathlib).
* `no_crossing_mixture`: the wire metric `a • δ_{12|34} + b • δ_{14|23}` with `a b > 0`
  (an ℓ¹ rectangle, a mixture of two crossing cuts) is not realized in a segment-rigid space.
  So no geometric mean of two crossing flattening ranks is a spectral point.
* `between_forces_segment`: if legs 3 and 4 both lie metrically between legs 1 and 2,
  then `d₃₄ = |d₁₃ - d₁₄|` (collinear). This pins the Alman–Li–Pratt 4-mode point.
* `euler_quadrilateral`: Euler's identity in real inner product spaces.
* `square_euler_iff` and `crofton_square_tight`: on symmetric square metrics
  `α Σ δ_i + β (δ_{12|34} + δ_{14|23})` Euler's quadrilateral inequality holds iff
  `β ≤ √2 α`, and the Euclidean (Crofton) square is exactly at equality.
-/

namespace Cat0Crossing

/-- Two points that both lie metrically between `x` and `z` are at the distance their
positions on the segment predict. True in CAT(0) (uniquely geodesic) spaces. -/
def SegmentRigid (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ x z y y' : X, dist x y + dist y z = dist x z → dist x y' + dist y' z = dist x z →
    dist y y' = |dist x y - dist x y'|

theorem segmentRigid_of_strictConvex (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] : SegmentRigid E := by
  intro x z y y' hy hy'
  obtain ⟨t, ⟨ht, -⟩, rfl⟩ := (dist_add_dist_eq_iff.mp hy)
  obtain ⟨t', ⟨ht', -⟩, rfl⟩ := (dist_add_dist_eq_iff.mp hy')
  rw [dist_lineMap_lineMap, dist_left_lineMap, dist_left_lineMap, Real.dist_eq,
    Real.norm_eq_abs, Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg,
    abs_of_nonneg ht, abs_of_nonneg ht']

/-- No mixture of the two crossing cuts `12|34` and `14|23` with positive weights is
realized by four points of a segment-rigid space. -/
theorem no_crossing_mixture {X : Type*} [PseudoMetricSpace X] (hX : SegmentRigid X)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (p₁ p₂ p₃ p₄ : X)
    (h12 : dist p₁ p₂ = b) (h23 : dist p₂ p₃ = a) (h34 : dist p₃ p₄ = b)
    (h41 : dist p₄ p₁ = a) (h13 : dist p₁ p₃ = a + b) (h24 : dist p₂ p₄ = a + b) :
    False := by
  have h14 : dist p₁ p₄ = a := by rw [dist_comm]; exact h41
  have h43 : dist p₄ p₃ = b := by rw [dist_comm]; exact h34
  have key := hX p₁ p₃ p₂ p₄ (by linarith) (by linarith)
  rw [h24, h12, h14] at key
  rcases abs_cases (b - a) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith

/-- Legs between legs 1 and 2 are forced onto one segment. -/
theorem between_forces_segment {X : Type*} [PseudoMetricSpace X] (hX : SegmentRigid X)
    (p₁ p₂ p₃ p₄ : X) (h3 : dist p₁ p₃ + dist p₃ p₂ = dist p₁ p₂)
    (h4 : dist p₁ p₄ + dist p₄ p₂ = dist p₁ p₂) :
    dist p₃ p₄ = |dist p₁ p₃ - dist p₁ p₄| :=
  hX p₁ p₂ p₃ p₄ h3 h4

open RealInnerProductSpace in
/-- Euler's quadrilateral identity: sides² = diagonals² + ‖x₁ - x₂ + x₃ - x₄‖². -/
theorem euler_quadrilateral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x₁ x₂ x₃ x₄ : E) :
    ‖x₁ - x₃‖ ^ 2 + ‖x₂ - x₄‖ ^ 2 + ‖x₁ - x₂ + x₃ - x₄‖ ^ 2 =
      ‖x₁ - x₂‖ ^ 2 + ‖x₂ - x₃‖ ^ 2 + ‖x₃ - x₄‖ ^ 2 + ‖x₄ - x₁‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left,
    inner_add_right]
  have c12 := real_inner_comm x₁ x₂
  have c13 := real_inner_comm x₁ x₃
  have c14 := real_inner_comm x₁ x₄
  have c23 := real_inner_comm x₂ x₃
  have c24 := real_inner_comm x₂ x₄
  have c34 := real_inner_comm x₃ x₄
  linarith

theorem euler_inequality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x₁ x₂ x₃ x₄ : E) :
    ‖x₁ - x₃‖ ^ 2 + ‖x₂ - x₄‖ ^ 2 ≤
      ‖x₁ - x₂‖ ^ 2 + ‖x₂ - x₃‖ ^ 2 + ‖x₃ - x₄‖ ^ 2 + ‖x₄ - x₁‖ ^ 2 := by
  have := euler_quadrilateral x₁ x₂ x₃ x₄
  nlinarith [sq_nonneg ‖x₁ - x₂ + x₃ - x₄‖]

/-- Symmetric square metric `α Σ δ_i + β (δ_{12|34} + δ_{14|23})`: sides `2α + β`,
diagonals `2α + 2β`. Euler's inequality holds iff `β ≤ √2 α`. -/
theorem square_euler_iff (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    2 * (2 * α + 2 * β) ^ 2 ≤ 4 * (2 * α + β) ^ 2 ↔ β ≤ Real.sqrt 2 * α := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have hs2 : Real.sqrt 2 < 2 := by nlinarith
  constructor
  · intro h
    by_contra hc'
    have hc : Real.sqrt 2 * α < β := not_le.mp hc'
    -- u = 2α+2β > √2 (2α+β) = √2 v, both nonnegative, so u² > 2 v²
    have hv : 0 ≤ 2 * α + β := by linarith
    have hu : Real.sqrt 2 * (2 * α + β) < 2 * α + 2 * β := by nlinarith
    have : (Real.sqrt 2 * (2 * α + β)) ^ 2 < (2 * α + 2 * β) ^ 2 := by
      have h0 : 0 ≤ Real.sqrt 2 * (2 * α + β) := by positivity
      nlinarith
    nlinarith
  · intro h
    have hu : 2 * α + 2 * β ≤ Real.sqrt 2 * (2 * α + β) := by nlinarith
    have h0 : 0 ≤ 2 * α + 2 * β := by linarith
    have : (2 * α + 2 * β) ^ 2 ≤ (Real.sqrt 2 * (2 * α + β)) ^ 2 := by nlinarith
    nlinarith

/-- The Crofton weights of the unit square (singletons `1 - √2/2`, crossing cuts `√2 - 1`)
sit exactly on the Euler boundary `β = √2 α`. -/
theorem crofton_square_tight : Real.sqrt 2 - 1 = Real.sqrt 2 * (1 - Real.sqrt 2 / 2) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- The pure crossing mixture (`α = 0`, `β > 0`) violates Euler's inequality. -/
theorem pure_crossing_violates (β : ℝ) (hβ : 0 < β) :
    ¬ (2 * (2 * 0 + 2 * β) ^ 2 ≤ 4 * (2 * 0 + β) ^ 2) := by
  nlinarith

end Cat0Crossing
