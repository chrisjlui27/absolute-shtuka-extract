import PairingBound.MuxIdentities

/-!
# The flat reading of the MUX pair, as a splitting

`MuxIdentities` proves `q ≤ ½ log 2` from Theorem B (the coding lemma). This file gives a second
proof that uses only superadditivity, and turns the flat reading `q = ½ log 2` into one splitting
condition.

The bit `m = MUX(c₀; c₁, c₂)` has an independent complement inside `E`:
`v = (c₀, c₁ if c₀ = 1 else c₂)` (`vsel`). The pair `(m, v)` is a bijection of `ZMod 8`, so
`𝓘(m) ∔ 𝓘(v) = 𝓘(E)` (`mux_vsel_split`), and `(c₀, c₁)` against `v` is again a `{2,1,1}` pair,
with pairing `t` (`pairing_sel_vsel`, by flipping `c₀`). Pairing `𝓘(c₀, c₁)` with
`𝓘(m) ∔ 𝓘(v)` gives `q + t ≤ 2 log 2` (`q_add_tee_le`), with equality exactly when the triangle
`(𝓘(m), 𝓘(v))` splits `𝓘(c₀, c₁)` (`q_add_tee_eq_iff_splits`). With `t ≥ log 2 + q`
(`MuxIdentities.log_two_add_q_le_tee`) this is `q ≤ ½ log 2` again (`q_le_half_of_superadditive`),
and the flat reading is the conjunction of the two equalities (`q_eq_half_iff`):

`q = ½ log 2  ⟺  (𝓘(m), 𝓘(v)) splits 𝓘(c₀, c₁)  ∧  t = log 2 + q`.

In a Hilbert space both would hold. The research memo (`research/mux-pairing-2/`) shows that every
local inequality we know (angles, superadditivity, the four-point inequality, on one or two copies)
is also consistent with `q = 0.3101 · log 2`, where neither holds.
-/

open Function Finset Real Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace MuxIdentities

open ModP CarryTriangle

variable {X : Type*} [CatZeroCone X] [EntropyCone X]

/-- The complement of the MUX bit: `v = (c₀, c₁ if c₀ = 1 else c₂)`. -/
def vsel (e : ZMod 8) : Bool × Bool := (c0 e, if c0 e then c1 e else c2 e)

/-- `m` and `v` are independent and together determine `E`: `𝓘(m) ∔ 𝓘(v) = 𝓘(E)`. -/
theorem mux_vsel_split :
    infoComp X mux ∔ infoComp X vsel = (1 : CenteredFamily X (ZMod 8)) := by
  rw [← infoComp_pair_of_balanced mux vsel ⟨Unit, fun _ => (), by decide⟩]
  exact infoComp_congr (by decide)

/-- `((c₀, c₁), v)` is a `{2,1,1}` pair: flipping `c₀` carries it to `((c₀, c₁), (c₀, m))`. -/
theorem pairing_sel_vsel : pairing X sel vsel = tee X := by
  rw [pairing_eq_of_perm (perm [1, 0, 3, 2, 5, 4, 7, 6]) (by decide) (l := sel) (l' := selMux)
    (by decide) (by decide)]
  rfl

/-- `⟪𝓘(c₀, c₁), 𝓘(E)⟫ = H(c₀, c₁) = 2 log 2`. -/
theorem inner_sel_one : ⟪infoComp X sel, (1 : CenteredFamily X (ZMod 8))⟫ = 2 * log 2 := by
  rw [inner_infoComp_one, norm_infoComp_sq, entropy_sel]

/-- **`q + t ≤ 2 log 2`**, by superadditivity against `𝓘(m) ∔ 𝓘(v) = 𝓘(E)`. -/
theorem q_add_tee_le : q X + tee X ≤ 2 * log 2 := by
  have k := inner_add_inner_le (infoComp X sel) (infoComp X mux) (infoComp X vsel)
  rw [mux_vsel_split, inner_sel_one] at k
  have hq : ⟪infoComp X sel, infoComp X mux⟫ = q X := inner_comm _ _
  have ht : ⟪infoComp X sel, infoComp X vsel⟫ = tee X := pairing_sel_vsel
  linarith

/-- Equality in `q + t ≤ 2 log 2` is the splitting of `𝓘(c₀, c₁)` by `(𝓘(m), 𝓘(v))`. -/
theorem q_add_tee_eq_iff_splits :
    q X + tee X = 2 * log 2 ↔ Splits (infoComp X mux) (infoComp X vsel) (infoComp X sel) := by
  have hq : ⟪infoComp X sel, infoComp X mux⟫ = q X := inner_comm _ _
  have ht : ⟪infoComp X sel, infoComp X vsel⟫ = tee X := pairing_sel_vsel
  rw [Splits, mux_vsel_split, inner_sel_one, hq, ht]
  constructor <;> intro h <;> linarith

/-- **`q ≤ ½ log 2` without the coding lemma**: `t ≥ log 2 + q` and `q + t ≤ 2 log 2`. -/
theorem q_le_half_of_superadditive : q X ≤ log 2 / 2 := by
  have := log_two_add_q_le_tee (X := X)
  have := q_add_tee_le (X := X)
  linarith

/-- **The flat reading as two equalities.** `q = ½ log 2` if and only if `(𝓘(m), 𝓘(v))` splits
`𝓘(c₀, c₁)` and the `{2,1,1}` pair is additive, `t = log 2 + q`. -/
theorem q_eq_half_iff :
    q X = log 2 / 2 ↔
      Splits (infoComp X mux) (infoComp X vsel) (infoComp X sel) ∧ tee X = log 2 + q X := by
  rw [← q_add_tee_eq_iff_splits]
  have lo := log_two_add_q_le_tee (X := X)
  have hi := q_add_tee_le (X := X)
  constructor
  · intro h; constructor <;> linarith
  · rintro ⟨h₁, h₂⟩; linarith

/-- At the flat reading `t = (3/2) log 2`, the mutual information of the `{2,1,1}` pair. -/
theorem tee_of_q_eq_half (h : q X = log 2 / 2) : tee X = 3 / 2 * log 2 := by
  obtain ⟨-, ht⟩ := (q_eq_half_iff (X := X)).1 h
  rw [ht, h]; ring

end MuxIdentities
