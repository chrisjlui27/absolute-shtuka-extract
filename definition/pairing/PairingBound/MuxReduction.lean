import Lib.CatZero.Basic

/-!
# The carry pairing is squeezed by the MUX pairing

Write `E` for a uniform residue mod `8` with bits `e₂ e₁ e₀`, `Z`, `Z'` for the top two binary
digits of `E` and of `E + 1`, and `s = ⟪𝓘(Z), 𝓘(Z')⟫`. The pairing threads know
`(2/3) log 2 ≤ s ≤ log 2` (`CarryTriangle.carry_pairing_bounds`). This file reduces the question to
a smaller pair: a bit `m` of `E` against a two-bit variable, with mutual information `½` bit, whose
pairing `q` lies in `[0.31, 0.5]` bit (a *MUX pair*: `m = MUX(c₁; c₂, c₃)` against `(c₁, c₂)` for
three independent fair bits).

Every step is one use of the superadditivity axiom `⟪z, x⟫ + ⟪z, y⟫ ≤ ⟪z, x ∔ y⟫` of a CAT(0) cone.
The information-theoretic input enters as hypotheses, each of which holds in every entropy cone of
Sernau's refactor by `info_pair` (independent pairs split), equivariance under `LocalPerm`
(isomorphic pairs of variables have equal pairings) and `norm_infoComp_sq`; the witnesses are
listed in the memo `research/second-entropy-cone/` with an exhaustive check (`witnesses.py`).

* `two_mul_le_of_split`: `𝓘(Z) = 𝓘(e₂) ∔ 𝓘(e₁ ⊕ e₂)` and each half pairs with `𝓘(Z')` to `q`, so
  `2q ≤ s`.
* `add_two_mul_le_of_frame`: the three matchings of one frame add up to `2 𝓘(E)`; against `𝓘(Z')`
  one of them pairs to `s` and two to `t` (a `{2,1,1}` pair), so `s + 2t ≤ 2 H(Z') = 4 log 2`.
* `le_of_split_mux`: a `{2,1,1}` matching is `𝓘(c₁) ∔ 𝓘(m)` with `⟪𝓘(c₁), ·⟫ = log 2` and the MUX
  half `q`, so `log 2 + q ≤ t`.
* `mux_squeeze`: together, `2q ≤ s ≤ 2 log 2 - 2q`. In particular `q = ½ log 2` (flat MUX pair)
  forces `s = log 2` (flat carry triangle).
* `mux_le_of_bottom`: if `s` is at the bottom, `𝓘(Z) ∔ 𝓘(Z') = (4/3) 𝓘(E)`
  (`CarryTriangle.carry_bottom_iff`), then `q ≤ (1/3) log 2`.
-/

open scoped NNReal CatZeroCone RealInnerProductSpace

namespace MuxReduction

open CatZeroCone

variable {X : Type*} [CatZeroCone X]

/-- A point that splits as `a ∔ b` pairs with any `z'` to at least the sum of the two pairings. -/
theorem two_mul_le_of_split {z z' a b : X} {q : ℝ} (hz : z = a ∔ b) (ha : q ≤ ⟪z', a⟫)
    (hb : q ≤ ⟪z', b⟫) : 2 * q ≤ ⟪z', z⟫ := by
  rw [hz]; linarith [inner_add_inner_le z' a b]

/-- Three points that add up to `2 e` pair with `z'` to at most `2 ⟪z', e⟫` in total. -/
theorem add_two_mul_le_of_frame {z' m₁ m₂ m₃ e : X} {s t : ℝ}
    (hframe : m₁ ∔ m₂ ∔ m₃ = (2 : ℝ≥0) • e) (h₁ : ⟪z', m₁⟫ = s) (h₂ : ⟪z', m₂⟫ = t)
    (h₃ : ⟪z', m₃⟫ = t) : s + 2 * t ≤ 2 * ⟪z', e⟫ := by
  have k₁ := inner_add_inner_le z' m₁ m₂
  have k₂ := inner_add_inner_le z' (m₁ ∔ m₂) m₃
  rw [hframe, CatZeroCone.inner_smul_right] at k₂
  push_cast at k₂
  linarith

/-- A split point whose first half pairs to `L` and second to `q` pairs to at least `L + q`. -/
theorem le_of_split_mux {m z' c d : X} {L q : ℝ} (hm : m = c ∔ d) (hc : ⟪z', c⟫ = L)
    (hd : ⟪z', d⟫ = q) : L + q ≤ ⟪z', m⟫ := by
  rw [hm, ← hc, ← hd]; exact inner_add_inner_le z' c d

/-- **The squeeze** `2q ≤ s ≤ 2L - 2q`, with `L = log 2`, `‖𝓘(Z')‖² = 2L` written as
`⟪𝓘(Z'), 𝓘(E)⟫ = 2L`. -/
theorem mux_squeeze {z z' a b m₁ m₂ m₃ e c d : X} {L q t : ℝ}
    (hz : z = a ∔ b) (ha : ⟪z', a⟫ = q) (hb : ⟪z', b⟫ = q)
    (hframe : m₁ ∔ m₂ ∔ m₃ = (2 : ℝ≥0) • e) (h₁ : ⟪z', m₁⟫ = ⟪z', z⟫) (h₂ : ⟪z', m₂⟫ = t)
    (h₃ : ⟪z', m₃⟫ = t) (he : ⟪z', e⟫ = 2 * L)
    (hm : m₂ = c ∔ d) (hc : ⟪z', c⟫ = L) (hd : ⟪z', d⟫ = q) :
    2 * q ≤ ⟪z', z⟫ ∧ ⟪z', z⟫ ≤ 2 * L - 2 * q := by
  have lo := two_mul_le_of_split hz ha.ge hb.ge
  have fr := add_two_mul_le_of_frame hframe h₁ h₂ h₃
  have mx := le_of_split_mux hm hc hd
  rw [h₂] at mx
  constructor <;> linarith

/-- **Flat MUX pair ⇒ flat carry triangle.** Under the hypotheses of `mux_squeeze`, `q = L/2`
forces `s = L`. -/
theorem carry_flat_of_mux_flat {z z' a b m₁ m₂ m₃ e c d : X} {L q t : ℝ}
    (hz : z = a ∔ b) (ha : ⟪z', a⟫ = q) (hb : ⟪z', b⟫ = q)
    (hframe : m₁ ∔ m₂ ∔ m₃ = (2 : ℝ≥0) • e) (h₁ : ⟪z', m₁⟫ = ⟪z', z⟫) (h₂ : ⟪z', m₂⟫ = t)
    (h₃ : ⟪z', m₃⟫ = t) (he : ⟪z', e⟫ = 2 * L)
    (hm : m₂ = c ∔ d) (hc : ⟪z', c⟫ = L) (hd : ⟪z', d⟫ = q) (hq : q = L / 2) :
    ⟪z', z⟫ = L := by
  obtain ⟨lo, hi⟩ := mux_squeeze hz ha hb hframe h₁ h₂ h₃ he hm hc hd
  subst hq; linarith

/-- **Bottom ⇒ small MUX pairing.** If `z ∔ z' = (4/3) e` (the bottom case of the carry triangle),
`z = a ∔ b` with `⟪a, b⟫ = 0`, `‖a‖² = L = ⟪a, e⟫` and `⟪a, z'⟫ = q`, then `q ≤ L/3`. Here `a = 𝓘(e₂)`,
`b = 𝓘(e₁ ⊕ e₂)`. -/
theorem mux_le_of_bottom {z z' a b e : X} {L q : ℝ} (hbot : z ∔ z' = (4 / 3 : ℝ≥0) • e)
    (hz : z = a ∔ b) (hab : ⟪a, b⟫ = 0) (haa : ‖a‖ ^ 2 = L) (hae : ⟪a, e⟫ = L)
    (hq : ⟪a, z'⟫ = q) : q ≤ L / 3 := by
  have k := inner_add_inner_le a z z'
  rw [hbot, CatZeroCone.inner_smul_right, hz, inner_self_coneAdd, hab, haa, hae, hq] at k
  push_cast at k
  linarith

end MuxReduction
