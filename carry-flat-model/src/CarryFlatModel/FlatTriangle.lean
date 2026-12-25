import CarryFlatModel.Numerics

/-!
# The single carry mod 8 in a zero-curvature model

`E` uniform mod 8, `Z` = top two binary digits of `E`, `Z'` = top two digits of `E + 1`.
`X_t` = top bit of `E + t` (`t = 0..3`). Then (checked by direct count, `flat_triangle_check.py`):

* `Z = (X₀, X₂)` and `Z' = (X₁, X₃)` with `X₀ ⊥ X₂`, `X₁ ⊥ X₃` independent uniform bits
  (a half-block shift is an XOR with the next digit);
* `I(X_t; X_{t+1}) = log 2 - h(1/4)` (nats) for the four cyclically adjacent pairs;
* `I(Z; Z') = log 2` (one bit).

In a **Hilbert space** (zero curvature) any assignment of points with the forced values
(`‖𝓘 V‖² = H(V)`, nested pairs pair to the smaller entropy, independent pairs are orthogonal) has
`𝓘 Z = 𝓘 X₀ + 𝓘 X₂` and `𝓘 Z' = 𝓘 X₁ + 𝓘 X₃` (the Gram entries force it), so with the clause
`s ≤ I` on the four bit pairs,

  `⟪𝓘 Z, 𝓘 Z'⟫ ≤ 4 (log 2 - h(1/4)) = 3 log 3 - 4 log 2 < log 2 = I(Z; Z')`   (`27 < 32`).

So the flat value `s = I` on the carry pair is impossible without curvature: the cone's `∔` must be
strictly superadditive on this pair by at least `5 log 2 - 3 log 3` (`0.245` bit).
-/

open Real

namespace CarryFlatModel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

local notation "⟪" x ", " y "⟫" => @inner ℝ V _ x y

/-- Forced Gram entries make a join of two orthogonal points their sum. -/
lemma join_eq_add (z a b : V) (h : ℝ) (hz : ‖z‖ ^ 2 = 2 * h) (ha : ‖a‖ ^ 2 = h) (hb : ‖b‖ ^ 2 = h)
    (hza : ⟪z, a⟫ = h) (hzb : ⟪z, b⟫ = h) (hab : ⟪a, b⟫ = 0) : z = a + b := by
  have : ‖z - (a + b)‖ ^ 2 = 0 := by
    rw [@norm_sub_sq_real, @norm_add_sq_real, inner_add_right, hza, hzb, ha, hb, hab, hz]; ring
  have := pow_eq_zero_iff (two_ne_zero) |>.mp this
  rw [norm_eq_zero, sub_eq_zero] at this
  exact this

/-- The mutual information of two adjacent top bits, in nats: `log 2 - h(1/4)`. -/
noncomputable def bitMI : ℝ := Real.log 2 - binEntropy (1 / 4)

lemma bitMI_eq : bitMI = 3 / 4 * Real.log 3 - Real.log 2 := by
  rw [bitMI, binEntropy_div 1 4 (by norm_num) (by norm_num), show (4 : ℝ) - 1 = 3 by norm_num, log4]
  simp; ring

/-- `4 · bitMI < log 2`, i.e. `3 log 3 < 5 log 2`, i.e. `27 < 32`. -/
lemma four_bitMI_lt : 4 * bitMI < Real.log 2 := by
  rw [bitMI_eq]
  have h : Real.log ((3 : ℝ) ^ 3) < Real.log ((2 : ℝ) ^ 5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

/-- **The single carry mod 8 is not flat in any zero-curvature model.** Points `x₀,…,x₃` for the four
top bits and `z, z'` for the two carry variables, with the forced Gram entries (one bit = `log 2`
nats) and the clause `s ≤ I` on the four adjacent bit pairs, give
`⟪z, z'⟫ ≤ 4·bitMI < log 2 = I(Z; Z')`. -/
theorem hilbert_carry_pair_not_flat (x₀ x₁ x₂ x₃ z z' : V)
    (h0 : ‖x₀‖ ^ 2 = Real.log 2) (h1 : ‖x₁‖ ^ 2 = Real.log 2) (h2 : ‖x₂‖ ^ 2 = Real.log 2)
    (h3 : ‖x₃‖ ^ 2 = Real.log 2)
    (hz : ‖z‖ ^ 2 = 2 * Real.log 2) (hz' : ‖z'‖ ^ 2 = 2 * Real.log 2)
    (hz0 : ⟪z, x₀⟫ = Real.log 2) (hz2 : ⟪z, x₂⟫ = Real.log 2)
    (hz1 : ⟪z', x₁⟫ = Real.log 2) (hz3 : ⟪z', x₃⟫ = Real.log 2)
    (h02 : ⟪x₀, x₂⟫ = 0) (h13 : ⟪x₁, x₃⟫ = 0)
    (s01 : ⟪x₀, x₁⟫ ≤ bitMI) (s12 : ⟪x₁, x₂⟫ ≤ bitMI) (s23 : ⟪x₂, x₃⟫ ≤ bitMI)
    (s30 : ⟪x₃, x₀⟫ ≤ bitMI) :
    ⟪z, z'⟫ ≤ 4 * bitMI ∧ ⟪z, z'⟫ < Real.log 2 := by
  have ez := join_eq_add z x₀ x₂ _ hz h0 h2 hz0 hz2 h02
  have ez' := join_eq_add z' x₁ x₃ _ hz' h1 h3 hz1 hz3 h13
  have hsum : ⟪z, z'⟫ = ⟪x₀, x₁⟫ + ⟪x₁, x₂⟫ + ⟪x₂, x₃⟫ + ⟪x₃, x₀⟫ := by
    rw [ez, ez', inner_add_left, inner_add_right, inner_add_right]
    rw [real_inner_comm x₂ x₁, real_inner_comm x₀ x₃]
    ring
  have hle : ⟪z, z'⟫ ≤ 4 * bitMI := by rw [hsum]; linarith
  exact ⟨hle, lt_of_le_of_lt hle four_bitMI_lt⟩

end CarryFlatModel
