import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The union angle is a metric: angle paths cannot beat Theorem A

In an entropy cone the Alexandrov angle at the apex between `𝓘(A)` and `𝓘(B)` is exact for a
nested pair (`A` a function of `B`): `cos = √(H(A) / H(B))`. Angles obey the triangle inequality,
so for any chain of variables `A = Z₀, Z₁, …, Zₖ = B` with consecutive members nested, the angle
between `𝓘(A)` and `𝓘(B)` is at most the sum of the nested angles. The best two-step chain goes
through the join `(A, B)`: it gives the *union angle*

  `Θ(A, B) = arccos √(H(A) / H(A,B)) + arccos √(H(B) / H(A,B))`,

whose cosine gives Theorem A (for the MUX pair, `q ≥ 0.3101` bit).

Main result (`unionAngle_triangle`): `Θ` itself satisfies the triangle inequality on all random
variables, `Θ(A, C) ≤ Θ(A, B) + Θ(B, C)`, using only the Shannon inequality
`H(A,C) ≤ H(A,B) + H(B,C) - H(B)`. Since `Θ` equals the nested angle on nested pairs, every chain
of nested steps, through any auxiliary variables on any number of copies, has total length at
least `Θ(A, B)`. So no argument made of exact nested angles and the triangle inequality can raise
a pairing above Theorem A's floor; for the MUX pair it stops at `0.3101` bit at every scale.

The statement is about real numbers: `a, b, c` stand for `H(A), H(B), H(C)` and `Jab, Jbc, Jac`
for the joint entropies.
-/

open Real

namespace PairingBound.UnionAngle

/-- The angle of a nested pair with entropies `a ≤ J`: `arccos √(a / J)`. -/
noncomputable def nestAngle (a J : ℝ) : ℝ := arccos (√(a / J))

/-- The union angle: the length of the path `A → (A, B) → B`, for `H(A) = a`, `H(B) = b`,
`H(A, B) = J`. -/
noncomputable def unionAngle (a b J : ℝ) : ℝ := nestAngle a J + nestAngle b J

theorem nestAngle_nonneg (a J : ℝ) : 0 ≤ nestAngle a J := arccos_nonneg _

theorem nestAngle_le_pi_div_two (a J : ℝ) : nestAngle a J ≤ π / 2 :=
  arccos_le_pi_div_two.2 (sqrt_nonneg _)

/-- `cos (arccos u + arccos v) = u v - √(1 - u²) √(1 - v²)` for `u, v ∈ [0, 1]`. -/
theorem cos_arccos_add_arccos {u v : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    cos (arccos u + arccos v) = u * v - √(1 - u ^ 2) * √(1 - v ^ 2) := by
  rw [cos_add, cos_arccos (by linarith) hu1, cos_arccos (by linarith) hv1, sin_arccos,
    sin_arccos]

/-- Two angles in `[0, π]` compare as their cosines do, reversed. -/
theorem le_of_cos_le {s t : ℝ} (_hs : 0 ≤ s) (hs' : s ≤ π) (ht : 0 ≤ t) (_ht' : t ≤ π)
    (h : cos t ≤ cos s) : s ≤ t := by
  by_contra hlt
  exact absurd h (not_le.2 (cos_lt_cos_of_nonneg_of_le_pi ht hs' (not_le.1 hlt)))

theorem sqrt_div_le_one {a J : ℝ} (ha : 0 ≤ a) (h : a ≤ J) : √(a / J) ≤ 1 := by
  rw [sqrt_le_one]
  rcases ha.eq_or_lt with rfl | ha
  · simp
  · exact (div_le_one (ha.trans_le h)).2 h

/-- A sum of two nested angles lies in `[0, π]`. -/
theorem add_nestAngle_mem (a J b K : ℝ) :
    0 ≤ nestAngle a J + nestAngle b K ∧ nestAngle a J + nestAngle b K ≤ π := by
  constructor
  · exact add_nonneg (nestAngle_nonneg ..) (nestAngle_nonneg ..)
  · linarith [nestAngle_le_pi_div_two a J, nestAngle_le_pi_div_two b K]

/-- The nested angle grows with the larger entropy. -/
theorem nestAngle_mono {a J T : ℝ} (ha : 0 ≤ a) (hJ : 0 < J) (h : J ≤ T) :
    nestAngle a J ≤ nestAngle a T :=
  arccos_le_arccos (sqrt_le_sqrt (div_le_div_of_nonneg_left ha hJ h))

/-- Triangle inequality along a chain `a ≤ J ≤ T` (in a cone it holds for any angles; here it is a
fact about the numbers). -/
theorem nestAngle_le_add {a J T : ℝ} (ha : 0 < a) (haJ : a ≤ J) (hJT : J ≤ T) :
    nestAngle a T ≤ nestAngle a J + nestAngle J T := by
  have hJ : 0 < J := ha.trans_le haJ
  have hT : 0 < T := hJ.trans_le hJT
  obtain ⟨h0, hπ⟩ := add_nestAngle_mem a J J T
  apply le_of_cos_le (arccos_nonneg _) (arccos_le_pi _) h0 hπ
  rw [nestAngle, nestAngle, cos_arccos_add_arccos (sqrt_nonneg _) (sqrt_div_le_one ha.le haJ)
    (sqrt_nonneg _) (sqrt_div_le_one hJ.le hJT),
    cos_arccos (by linarith [sqrt_nonneg (a / T)]) (sqrt_div_le_one ha.le (haJ.trans hJT)),
    ← sqrt_mul (div_nonneg ha.le hJ.le)]
  have : a / J * (J / T) = a / T := by field_simp
  rw [this]
  linarith [mul_nonneg (sqrt_nonneg (1 - √(a / J) ^ 2)) (sqrt_nonneg (1 - √(J / T) ^ 2))]

/-- **Key step.** For `b ≤ x, y` and `T = x + y - b` (the largest joint entropy of two variables
`X, Y` of entropies `x, y` that share `b`), the path through the join is no longer than the path
through the shared part: `Θ(x, y; T) ≤ arccos √(b/x) + arccos √(b/y)`. -/
theorem key {b x y : ℝ} (hb : 0 < b) (hx : b ≤ x) (hy : b ≤ y) :
    nestAngle x (x + y - b) + nestAngle y (x + y - b) ≤ nestAngle b x + nestAngle b y := by
  set T := x + y - b with hTdef
  have hx0 : 0 < x := hb.trans_le hx
  have hy0 : 0 < y := hb.trans_le hy
  have hT : 0 < T := by rw [hTdef]; linarith
  obtain ⟨h0, hπ⟩ := add_nestAngle_mem x T y T
  obtain ⟨h0', hπ'⟩ := add_nestAngle_mem b x b y
  apply le_of_cos_le h0 hπ h0' hπ'
  have hxT : x ≤ T := by rw [hTdef]; linarith
  have hyT : y ≤ T := by rw [hTdef]; linarith
  rw [nestAngle, nestAngle, nestAngle, nestAngle,
    cos_arccos_add_arccos (sqrt_nonneg _) (sqrt_div_le_one hx0.le hxT) (sqrt_nonneg _)
      (sqrt_div_le_one hy0.le hyT),
    cos_arccos_add_arccos (sqrt_nonneg _) (sqrt_div_le_one hb.le hx) (sqrt_nonneg _)
      (sqrt_div_le_one hb.le hy)]
  simp only [sq_sqrt (div_nonneg hx0.le hT.le), sq_sqrt (div_nonneg hy0.le hT.le),
    sq_sqrt (div_nonneg hb.le hx0.le), sq_sqrt (div_nonneg hb.le hy0.le)]
  have e1 : 1 - x / T = (y - b) / T := by field_simp; rw [hTdef]; ring
  have e2 : 1 - y / T = (x - b) / T := by field_simp; rw [hTdef]; ring
  have e3 : 1 - b / x = (x - b) / x := by field_simp
  have e4 : 1 - b / y = (y - b) / y := by field_simp
  rw [e1, e2, e3, e4]
  simp only [sqrt_div' _ hT.le, sqrt_div' _ hx0.le, sqrt_div' _ hy0.le]
  -- Name the square roots.
  set A := √x
  set B := √y
  set U := √(x - b)
  set V := √(y - b)
  set S := √T
  set β := √b
  have hA : A ^ 2 = x := sq_sqrt hx0.le
  have hB : B ^ 2 = y := sq_sqrt hy0.le
  have hU : U ^ 2 = x - b := sq_sqrt (by linarith)
  have hV : V ^ 2 = y - b := sq_sqrt (by linarith)
  have hS : S ^ 2 = T := sq_sqrt hT.le
  have hβ : β ^ 2 = b := sq_sqrt hb.le
  have A0 : 0 < A := sqrt_pos.2 hx0
  have B0 : 0 < B := sqrt_pos.2 hy0
  have S0 : 0 < S := sqrt_pos.2 hT
  have U0 : 0 ≤ U := sqrt_nonneg _
  have V0 : 0 ≤ V := sqrt_nonneg _
  -- Goal: β/A * (β/B) - U/A * (V/B) ≤ A/S * (B/S) - V/S * (U/S).
  have lhs : β / A * (β / B) - U / A * (V / B) = (b - U * V) / (A * B) := by
    rw [← hβ]; field_simp
  have rhs : A / S * (B / S) - V / S * (U / S) = (A * B - U * V) / T := by
    rw [← hS]; field_simp
  rw [lhs, rhs, div_le_div_iff₀ (mul_pos A0 B0) hT]
  -- `(A B - U V) A B - (b - U V) T = U V (U V + T - A B) ≥ 0`.
  have hAB : A * B ≤ T := by nlinarith [sq_nonneg (A - B)]
  have hUV : 0 ≤ U * V := mul_nonneg U0 V0
  have hxy : (A * B) ^ 2 = (b + U ^ 2) * (b + V ^ 2) := by rw [mul_pow, hA, hB, hU, hV]; ring
  nlinarith [mul_nonneg hUV (by linarith : (0 : ℝ) ≤ U * V + T - A * B)]

/-- **The union angle is a metric.** For entropies `a, b, c > 0` and joint entropies with
`max ≤ joint` and the Shannon inequality `H(A,C) ≤ H(A,B) + H(B,C) - H(B)` (which holds since
`H(A,C) ≤ H(A,B,C) ≤ H(A,B) + H(B,C) - H(B)`), `Θ(A, C) ≤ Θ(A, B) + Θ(B, C)`. -/
theorem unionAngle_triangle {a b c Jab Jbc Jac : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≤ Jab) (hba : b ≤ Jab) (hbc : b ≤ Jbc) (hcb : c ≤ Jbc) (hac : a ≤ Jac)
    (hsub : Jac ≤ Jab + Jbc - b) :
    unionAngle a c Jac ≤ unionAngle a b Jab + unionAngle b c Jbc := by
  have hJac : 0 < Jac := ha.trans_le hac
  have h1 := nestAngle_mono ha.le hJac hsub
  have h2 := nestAngle_mono hc.le hJac hsub
  have h3 := nestAngle_le_add ha hab (by linarith : Jab ≤ Jab + Jbc - b)
  have h4 := nestAngle_le_add hc hcb (by linarith : Jbc ≤ Jab + Jbc - b)
  have h5 := key hb hba hbc
  simp only [unionAngle]
  linarith

/-- On a nested pair (`H(A, B) = H(B)`) the union angle is the exact nested angle. -/
theorem unionAngle_nested {a b : ℝ} (hb : 0 < b) : unionAngle a b b = nestAngle a b := by
  simp [unionAngle, nestAngle, div_self hb.ne']

end PairingBound.UnionAngle
