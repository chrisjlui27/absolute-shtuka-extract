import Mathlib

/-!
# Full 14-point CAT(1) carrier at ℤ/4: the `{3,1}` partitions (round 5, `full-carrier`)

Units: entropies in units of `log 2`.  `H_b = 1`, `H_W = 3/2`, `H_D = 2`,
`x := H_A = 2 - (3/4) log₂ 3` for the four `{3,1}` partitions `A_i`.

Exact facts formalised here (all arithmetic; the geometry is in the memo):

1. `chain_cos` : for a chain `P ≤ Q ≤ R` the cosines multiply,
   `√(H_P/H_Q) * √(H_Q/H_R) = √(H_P/H_R)` (spherical Pythagoras: comparison angle `π/2` at `Q`).
2. `gammaMinus_sq` : the comparison angle `γ₋` at `D` of the triangle `(A₀, D, W₋)` has
   `cos² γ₋ = x/(6-3x)`.
3. `x_gt_four_fifths` : `4/5 < x`, equivalent to `3^5 < 2^8`.
   `x_lt_one` : `x < 1` (i.e. `H_A < log 2`), equivalent to `2^4 < 3^3`; it makes the comparison
   angle of `(A, D, b)` obtuse.
4. `model_link_sum` and `no_thin_point_in_model_link` : in the model link
   `Σ₀ = {e₁,e₂,e₃} * S²`, the three `W₋` directions admit no point `c` with
   `cos d(c, W₋ᵢ) ≥ cos γ₋` for all `i` (their sum is at most `√2`, but `3 cos γ₋ > √2`).
   Combined with the CAT(1) projection lemma (memo §2) this kills every carrier whose link at
   `D` contains `Σ₀` π-convexly, so it also kills every Reshetnyak gluing of `{3,1}`-chambers
   onto `tripod * S²`.
-/

open Real

namespace AdelesModPrimes.FullCarrier

/-- Spherical Pythagoras for chains of partitions: `cos θ(P,R) = cos θ(P,Q) · cos θ(Q,R)`. -/
theorem chain_cos (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) :
    √(a / b) * √(b / c) = √(a / c) := by
  rw [← Real.sqrt_mul (div_nonneg ha hb.le)]
  congr 1
  field_simp

/-- With `cos θ(A,W) = √(x/(3/2))`, `cos θ(A,D) = √(x/2)`, `cos θ(W,D) = √3/2`, the comparison
angle `γ₋` at `D` satisfies `cos γ₋ = cos θ(A,W)·(1/4) / (sin θ(A,D) · (1/2))`; squared, this is
`(2x/3) / (4 (1 - x/2)) = x / (6 - 3x)`. -/
theorem gammaMinus_sq (x : ℝ) (hx : x < 2) :
    (2 * x / 3) / (4 * (1 - x / 2)) = x / (6 - 3 * x) := by
  have h1 : (4 * (1 - x / 2)) = (2 / 3) * (6 - 3 * x) := by ring
  have h2 : (6 - 3 * x) ≠ 0 := by intro h; linarith
  rw [h1, div_mul_eq_div_div, show 2 * x / 3 / (2 / 3) = x by ring]

/-- the numerator of the comparison cosine at `D`, using the chain identity
`cos θ(A,D) = cos θ(A,W) · cos θ(W,D)` with `cos θ(W,D) = √3/2`. -/
theorem gammaMinus_num (cAW : ℝ) :
    cAW - (cAW * (√3 / 2)) * (√3 / 2) = cAW / 4 := by
  have h3 : √3 * √3 = (3:ℝ) := Real.mul_self_sqrt (by norm_num)
  have : cAW * (√3 / 2) * (√3 / 2) = cAW * (√3 * √3) / 4 := by ring
  rw [this, h3]; ring

theorem thin_iff (x : ℝ) (_h0 : 0 < x) (h2 : x < 2) :
    (2:ℝ) / 9 < x / (6 - 3 * x) ↔ 4 / 5 < x := by
  have hd : 0 < 6 - 3 * x := by linarith
  rw [lt_div_iff₀ hd]
  constructor <;> intro h <;> linarith

lemma log2_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- `5 log 3 < 8 log 2`, i.e. `3^5 = 243 < 256 = 2^8`. -/
theorem five_log3_lt_eight_log2 : 5 * Real.log 3 < 8 * Real.log 2 := by
  have h1 : Real.log ((3:ℝ) ^ 5) < Real.log ((2:ℝ) ^ 8) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  linarith

/-- `4 log 2 < 3 log 3`, i.e. `2^4 = 16 < 27 = 3^3`. -/
theorem four_log2_lt_three_log3 : 4 * Real.log 2 < 3 * Real.log 3 := by
  have h1 : Real.log ((2:ℝ) ^ 4) < Real.log ((3:ℝ) ^ 3) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  linarith

/-- `H_A / log 2 = 2 - (3/4) log₂ 3`. -/
noncomputable def xA : ℝ := 2 - (3 / 4) * (Real.log 3 / Real.log 2)

theorem x_gt_four_fifths : 4 / 5 < xA := by
  have hl := log2_pos'
  have h := five_log3_lt_eight_log2
  unfold xA
  have : Real.log 3 / Real.log 2 < 8 / 5 := by
    rw [div_lt_iff₀ hl]; linarith
  linarith

theorem x_lt_one : xA < 1 := by
  have hl := log2_pos'
  have h := four_log2_lt_three_log3
  unfold xA
  have : 4 / 3 < Real.log 3 / Real.log 2 := by
    rw [lt_div_iff₀ hl]; linarith
  linarith

theorem x_pos : 0 < xA := by linarith [x_gt_four_fifths]

/-- `cos² γ₋ > 2/9` for the actual `x = H_A/log 2`. -/
theorem gammaMinus_sq_gt : (2:ℝ) / 9 < xA / (6 - 3 * xA) :=
  (thin_iff xA x_pos (by linarith [x_lt_one])).2 x_gt_four_fifths

/-- Obtuse comparison angle at `D` for `(A, D, b)`: in units of `log 2`,
`cos θ(A,b) - cos θ(A,D) cos(π/4) = (x - 1/2)/√x - √x/2 = (x - 1)/(2√x) < 0`. -/
theorem cmp_Ab_obtuse : (xA - 1 / 2) / √xA - √xA / 2 < 0 := by
  have hx := x_pos
  have hs : 0 < √xA := Real.sqrt_pos.2 hx
  have hss : √xA * √xA = xA := Real.mul_self_sqrt hx.le
  have : (xA - 1 / 2) / √xA - √xA / 2 = (xA - 1) / (2 * √xA) := by
    field_simp; nlinarith [hss]
  rw [this]
  apply div_neg_of_neg_of_pos
  · linarith [x_lt_one]
  · positivity

/-- In the model link `Σ₀ = {e₁,e₂,e₃} * S²` a point is `(e_k, ζ, ψ)`, `c = cos ψ ≥ 0`,
`s = sin ψ ∈ [0,1]`, `uᵢ = ⟨ζ, -zᵢ⟩` with `Σ uᵢ² ≤ 1`.  The three `W₋ᵢ = cos α eᵢ - sin α zᵢ`
(`cos α = 1/√3`, `sin α = √2/√3`) give `Σᵢ cos d(c, W₋ᵢ) = -c/√3 + s(√2/√3)(u₀+u₁+u₂) ≤ √2`. -/
theorem model_link_sum (c s u0 u1 u2 : ℝ) (hc : 0 ≤ c) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hu : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 ≤ 1) :
    -c / √3 + s * (√2 / √3) * (u0 + u1 + u2) ≤ √2 := by
  have h3 : √3 * √3 = (3:ℝ) := Real.mul_self_sqrt (by norm_num)
  have p3 : 0 < √3 := by positivity
  have p2 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hsum : u0 + u1 + u2 ≤ √3 := by
    have hsq : (u0 + u1 + u2) ^ 2 ≤ 3 := by
      nlinarith [sq_nonneg (u0 - u1), sq_nonneg (u1 - u2), sq_nonneg (u0 - u2)]
    by_cases h : u0 + u1 + u2 ≤ 0
    · linarith
    · push Not at h
      nlinarith [h3]
  have t1 : -c / √3 ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg <;> linarith
  have t2 : s * (√2 / √3) * (u0 + u1 + u2) ≤ √2 := by
    have hk : 0 ≤ s * (√2 / √3) := by positivity
    calc s * (√2 / √3) * (u0 + u1 + u2) ≤ s * (√2 / √3) * √3 :=
          mul_le_mul_of_nonneg_left hsum hk
      _ = s * √2 := by field_simp
      _ ≤ √2 := by nlinarith
  linarith

/-- **No thin point in the model link.**  There is no point of `Σ₀` whose cosines to the three
`W₋` directions are all `≥ cos γ₋ = √(x/(6-3x))`. -/
theorem no_thin_point_in_model_link (c s u0 u1 u2 : ℝ) (hc : 0 ≤ c) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hu : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 ≤ 1) (v0 v1 v2 : ℝ)
    (hv : v0 + v1 + v2 = -c / √3 + s * (√2 / √3) * (u0 + u1 + u2))
    (g : ℝ) (hg : g = √(xA / (6 - 3 * xA)))
    (hv0 : g ≤ v0) (hv1 : g ≤ v1) (hv2 : g ≤ v2) : False := by
  have hsum := model_link_sum c s u0 u1 u2 hc hs hs1 hu
  have hg2 : (2:ℝ) / 9 < g ^ 2 := by
    rw [hg, Real.sq_sqrt]
    · exact gammaMinus_sq_gt
    · apply div_nonneg x_pos.le; linarith [x_lt_one]
  have hgpos : 0 ≤ g := by rw [hg]; exact Real.sqrt_nonneg _
  -- 3g ≤ √2 would give 9 g² ≤ 2
  have h3g : 3 * g ≤ √2 := by linarith
  have h22 : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  nlinarith [h3g, h22, hgpos]

end AdelesModPrimes.FullCarrier

#print axioms AdelesModPrimes.FullCarrier.chain_cos
#print axioms AdelesModPrimes.FullCarrier.gammaMinus_sq
#print axioms AdelesModPrimes.FullCarrier.gammaMinus_num
#print axioms AdelesModPrimes.FullCarrier.x_gt_four_fifths
#print axioms AdelesModPrimes.FullCarrier.x_lt_one
#print axioms AdelesModPrimes.FullCarrier.gammaMinus_sq_gt
#print axioms AdelesModPrimes.FullCarrier.cmp_Ab_obtuse
#print axioms AdelesModPrimes.FullCarrier.model_link_sum
#print axioms AdelesModPrimes.FullCarrier.no_thin_point_in_model_link
