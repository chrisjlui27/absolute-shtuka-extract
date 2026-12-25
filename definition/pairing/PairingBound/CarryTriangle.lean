import PairingBound.InfoTheory.CodingLemma

/-!
# The carry triangle

Write `E` for a uniform residue mod `8` and `Z`, `Z'` for the top two binary digits of `E` and of
`E + 1`. Then `I(Z; Z') = 1` bit, and the open question of the pairing threads is whether
`s = ⟪𝓘(Z), 𝓘(Z')⟫` equals `log 2` (flat triangle) or lies below it. This file proves, for every
entropy cone `X` of Sernau's refactor:

* `not_cancel` (no entropy cone is flat): for every nontrivial finite abelian group `β` there are
  points `a`, `b`, `c` with `a ∔ b = a ∔ c`, `⟪b, c⟫ = 0` and `‖b‖² = ‖c‖² = log |β|`. So `∔` does not
  cancel, and no map into an inner product space turns `∔` into `+` and keeps inner products
  (`no_flat_embedding`). With `β = ZMod q` this holds at every prime.
* `carry_pairing_bounds`: `(2/3) log 2 ≤ s ≤ log 2`.
* `carry_bottom_iff`: `s = (2/3) log 2` if and only if `𝓘(Z) ∔ 𝓘(Z') = (4/3) 𝓘(E)`, i.e. the sum
  lies on the ray of `𝓘(E)`. Any value above the bottom needs `𝓘(Z) ∔ 𝓘(Z')` off that ray.
* `carry_curvature`: the pairing exceeds the sum of the four pairings of the bits `e₂, e₁` of `Z`
  with the bits `X₁, Y'` of `Z'` by at least `(5/3) log 2 - (3/4) log 3` (`0.478` bit). In an inner
  product space the two would be equal.

Everything is stated for families on `ZMod 8` (`infoComp`), so `𝓘(E)` is the family `1`.
-/

open Function Finset Real Discrete CatZeroCone
open Fintype (card)
open scoped NNReal RealInnerProductSpace BigOperators

namespace CarryTriangle

variable {X : Type*} [CatZeroCone X] [ModP.EntropyCone X]

/-! ### No entropy cone is flat -/

section NotFlat

variable {β : Type} [AddCommGroup β] [Fintype β] [Nonempty β]

/-- **`∔` does not cancel.** For a uniform `E` in a finite abelian group `β` and an independent
uniform `D`, `𝓘(D) ∔ 𝓘(E + D) = 𝓘(D) ∔ 𝓘(E)` while `𝓘(E + D)` and `𝓘(E)` are orthogonal, both of
squared norm `log |β|`. This is Sernau's example (docstring of `EntropyCone`) with any group. -/
theorem not_cancel : ∃ a b c : X, a ∔ b = a ∔ c ∧ ⟪b, c⟫ = 0 ∧
    ‖b‖ ^ 2 = log (card β) ∧ ‖c‖ ^ 2 = log (card β) := by
  set E := ModP.uniformVariable β
  have hE : Uniform E := ModP.uniform_uniformVariable β
  obtain ⟨D, hD, indep⟩ := hE.dependsOnFinite.exists_uniform_independent β
  -- `E + D` is uniform and independent of `E`, by the one-time pad with `D` as the pad.
  have pad := hD.add_comp_and_independent indep (id : β → β)
  have hED : Independent (E + D) E := by
    have h := pad.2
    rwa [show D + id ∘ E = E + D from add_comm _ _] at h
  have uED : Uniform (E + D) := by
    have h := pad.1
    rwa [show D + id ∘ E = E + D from add_comm _ _] at h
  refine ⟨ModP.info X D, ModP.info X (E + D), ModP.info X E, ?_, ?_, ?_, ?_⟩
  · have h := ModP.info_add_comp_coneAdd_info (X := X) hE indep.symm (id : β → β)
    rw [show E + id ∘ D = E + D from rfl] at h
    rw [coneAdd_comm, h, coneAdd_comm]
  · exact hED.inner_eq_zero ModP.dependsOnVar_info ModP.dependsOnVar_info
  · rw [ModP.norm_info_sq uED.dependsOnFinite, show E + D = id ∘ (E + D) from rfl,
      uED.entropy_comp, isBalanced_id.entropy_eq]
  · rw [ModP.norm_info_sq hE.dependsOnFinite, show E = id ∘ E from rfl,
      hE.entropy_comp, isBalanced_id.entropy_eq]

/-- **No entropy cone is flat.** If the group `β` has at least two elements, no map `φ` of the cone
into a real inner product space turns `∔` into `+` and keeps inner products. -/
theorem no_flat_embedding (two : 1 < card β) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (φ : X → V) (add : ∀ a b, φ (a ∔ b) = φ a + φ b)
    (hinner : ∀ a b, Inner.inner ℝ (φ a) (φ b) = ⟪a, b⟫) : False := by
  obtain ⟨a, b, c, h, hbc, hb, hc⟩ := not_cancel (X := X) (β := β)
  have same : φ b = φ c := by
    have := congrArg φ h
    rw [add, add] at this
    exact add_left_cancel this
  have pos : 0 < log (card β) := log_pos (by exact_mod_cast two)
  have hb' : Inner.inner ℝ (φ b) (φ b) = log (card β) := by rw [hinner, CatZeroCone.inner_self, hb]
  have hbc' : Inner.inner ℝ (φ b) (φ c) = 0 := by rw [hinner, hbc]
  rw [same] at hb' hbc'
  linarith [real_inner_self_nonneg (x := φ c)]

end NotFlat

/-! ### Entropies on `ZMod 8` -/

/-- The entropy on a finite set is `log |Γ|` minus the mean log size of the fibres. -/
theorem entropy_eq_log_sub {Γ α : Type} [Fintype Γ] [Nonempty Γ] (f : Γ → α) :
    univ.entropy f = log (card Γ) - 𝔼 ω, log #((univ : Finset Γ).fibre f ω) := by
  simp only [Finset.entropy]
  rw [show (𝔼 ω ∈ (univ : Finset Γ), univ.surprisal f (f ω)) =
      𝔼 ω ∈ (univ : Finset Γ), (log #(univ : Finset Γ) - log #((univ : Finset Γ).fibre f ω)) from
    expect_congr rfl fun ω _ => surprisal_eq_log_sub (mem_univ ω)]
  rw [expect_sub_distrib, expect_const univ_nonempty, card_univ]

/-- Size of a fibre, by evaluation. -/
theorem card_fibre {Γ α : Type} [Fintype Γ] [DecidableEq α] (f : Γ → α) (ω : Γ) :
    #((univ : Finset Γ).fibre f ω) = #((univ : Finset Γ).filter fun χ => f χ = f ω) := by
  classical
  simp only [Finset.fibre]
  convert rfl

/-- The top two binary digits of a residue mod `8`. -/
def top (e : ZMod 8) : ℕ := e.val / 2

/-- The top two digits after adding `1`. -/
def top' (e : ZMod 8) : ℕ := (e + 1).val / 2

/-- The top bit `e₂` of `E`. -/
def bit2 (e : ZMod 8) : ℕ := e.val / 4

/-- The middle bit `e₁` of `E`. -/
def bit1 (e : ZMod 8) : ℕ := e.val / 2 % 2

/-- The top bit `X₁` of `E + 1`. -/
def bit2' (e : ZMod 8) : ℕ := (e + 1).val / 4

/-- The middle bit `Y'` of `E + 1`. -/
def bit1' (e : ZMod 8) : ℕ := (e + 1).val / 2 % 2

theorem log_eight : log (8 : ℝ) = 3 * log 2 := by
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring

theorem log_four : log (4 : ℝ) = 2 * log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring

/-- Evaluate an entropy on `ZMod 8` from the sizes of the eight fibres. -/
theorem entropy_eight {α : Type} [DecidableEq α] (f : ZMod 8 → α) :
    univ.entropy f = 3 * log 2 - (∑ ω : ZMod 8,
      log (#((univ : Finset (ZMod 8)).filter fun χ => f χ = f ω) : ℝ)) / 8 := by
  rw [entropy_eq_log_sub, expect_eq_sum_div_card]
  simp only [card_fibre, card_univ, ZMod.card]
  push_cast
  rw [log_eight]

/-- An entropy on `ZMod 8` whose fibres all have `k` elements is `log 8 - log k`. -/
theorem entropy_eight_const {α : Type} [DecidableEq α] (f : ZMod 8 → α) (k : ℕ)
    (h : ∀ ω : ZMod 8, #((univ : Finset (ZMod 8)).filter fun χ => f χ = f ω) = k) :
    univ.entropy f = 3 * log 2 - log k := by
  rw [entropy_eight]
  simp only [h, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  push_cast
  ring

theorem entropy_top : univ.entropy top = 2 * log 2 := by
  rw [entropy_eight_const top 2 (by decide)]; push_cast; ring

theorem entropy_top' : univ.entropy top' = 2 * log 2 := by
  rw [entropy_eight_const top' 2 (by decide)]; push_cast; ring

theorem entropy_pair_top : univ.entropy (fun e => (top e, top' e)) = 3 * log 2 := by
  rw [entropy_eight_const _ 1 (by decide)]; simp

theorem entropy_bit {f : ZMod 8 → ℕ}
    (h : ∀ ω : ZMod 8, #((univ : Finset (ZMod 8)).filter fun χ => f χ = f ω) = 4) :
    univ.entropy f = log 2 := by
  rw [entropy_eight_const f 4 h]; push_cast; rw [log_four]; ring

theorem entropy_pair_indep {f g : ZMod 8 → ℕ}
    (h : ∀ ω : ZMod 8,
      #((univ : Finset (ZMod 8)).filter fun χ => (f χ, g χ) = (f ω, g ω)) = 2) :
    univ.entropy (fun e => (f e, g e)) = 2 * log 2 := by
  rw [entropy_eight_const _ 2 h]; push_cast; ring

/-- The one dependent pair: `(e₂, X₁)` takes its values with probabilities `3/8, 1/8, 3/8, 1/8`. -/
theorem entropy_pair_bit2 :
    univ.entropy (fun e => (bit2 e, bit2' e)) = 3 * log 2 - 3 / 4 * log 3 := by
  rw [entropy_eight]
  have c : ∀ ω : ZMod 8, #((univ : Finset (ZMod 8)).filter
      fun χ => (bit2 χ, bit2' χ) = (bit2 ω, bit2' ω)) = if bit2 ω = bit2' ω then 3 else 1 := by
    decide
  have six : #((univ : Finset (ZMod 8)).filter fun ω => bit2 ω = bit2' ω) = 6 := by decide
  have sum : (∑ ω : ZMod 8, log (#((univ : Finset (ZMod 8)).filter
      fun χ => (bit2 χ, bit2' χ) = (bit2 ω, bit2' ω)) : ℝ)) = 6 * log 3 := by
    simp only [c]
    rw [show (∑ ω : ZMod 8, log (((if bit2 ω = bit2' ω then 3 else 1 : ℕ)) : ℝ)) =
        ∑ ω : ZMod 8, (if bit2 ω = bit2' ω then log 3 else 0) from
      sum_congr rfl fun ω _ => by split_ifs <;> simp]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, six]
    simp
  rw [sum]
  ring

/-! ### The carry pair -/

/-- `x = 𝓘(Z)`, the family of the top two digits. -/
noncomputable abbrev x (X : Type*) [CatZeroCone X] [ModP.EntropyCone X] :
    ModP.CenteredFamily X (ZMod 8) := ModP.infoComp X top

/-- `z = 𝓘(Z')`, the family of the top two digits after a carry-in of `1`. -/
noncomputable abbrev z (X : Type*) [CatZeroCone X] [ModP.EntropyCone X] :
    ModP.CenteredFamily X (ZMod 8) := ModP.infoComp X top'

theorem norm_x_sq : ‖x X‖ ^ 2 = 2 * log 2 := by rw [ModP.norm_infoComp_sq, entropy_top]

theorem norm_z_sq : ‖z X‖ ^ 2 = 2 * log 2 := by rw [ModP.norm_infoComp_sq, entropy_top']

theorem norm_one_sq : ‖(1 : ModP.CenteredFamily X (ZMod 8))‖ ^ 2 = 3 * log 2 := by
  rw [ModP.norm_one_sq, ZMod.card]; push_cast; exact log_eight

/-- The mass of `x ∔ z` is `4 log 2`. -/
theorem inner_sum_one : ⟪x X ∔ z X, 1⟫ = 4 * log 2 := by
  rw [ModP.inner_coneAdd_one, ModP.inner_infoComp_one, ModP.inner_infoComp_one, norm_x_sq,
    norm_z_sq]
  ring

theorem norm_sum_sq : ‖x X ∔ z X‖ ^ 2 = 4 * log 2 + 2 * ⟪x X, z X⟫ := by
  rw [norm_coneAdd_sq, norm_x_sq, norm_z_sq]; ring

/-- **The band.** `(2/3) log 2 ≤ s ≤ log 2`. The lower bound is Cauchy–Schwarz for `x ∔ z` against
`𝓘(E)`; the upper bound is Theorem B, as `I(Z; Z') = log 2`. -/
theorem carry_pairing_bounds : 2 / 3 * log 2 ≤ ⟪x X, z X⟫ ∧ ⟪x X, z X⟫ ≤ log 2 := by
  have l2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  constructor
  · have cs := inner_le_norm_mul_norm (x X ∔ z X) (1 : ModP.CenteredFamily X (ZMod 8))
    rw [inner_sum_one] at cs
    have sq : (4 * log 2) ^ 2 ≤ ‖x X ∔ z X‖ ^ 2 * ‖(1 : ModP.CenteredFamily X (ZMod 8))‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) cs 2
    rw [norm_sum_sq, norm_one_sq] at sq
    nlinarith
  · have B := ModP.pairing_le_mutualInfo (X := X) ModP.codingLemma top top'
    simp only [ModP.pairing] at B
    rw [entropy_top, entropy_top', entropy_pair_top] at B
    linarith

/-- **The bottom of the band is the ray of `𝓘(E)`.** `s = (2/3) log 2` if and only if
`𝓘(Z) ∔ 𝓘(Z') = (4/3) 𝓘(E)`. So a flat triangle (`s = log 2`), or any value above the bottom, needs
the sum `𝓘(Z) ∔ 𝓘(Z')` to leave the ray of `𝓘(E)`. -/
theorem carry_bottom_iff :
    ⟪x X, z X⟫ = 2 / 3 * log 2 ↔ x X ∔ z X = (4 / 3 : ℝ≥0) • (1 : ModP.CenteredFamily X (ZMod 8)) := by
  have l2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  constructor
  · intro hs
    apply eq_of_norm_sq_add_norm_sq_le_two_mul_inner
    rw [norm_sum_sq, hs, CatZeroCone.norm_smul, mul_pow, norm_one_sq, CatZeroCone.inner_smul_right, inner_sum_one]
    push_cast
    nlinarith
  · intro h
    have := norm_sum_sq (X := X)
    rw [h, CatZeroCone.norm_smul, mul_pow, norm_one_sq] at this
    push_cast at this
    nlinarith

/-! ### Curvature at the carry -/

/-- **Curvature at the carry.** In an inner product space `x = 𝓘(e₂) + 𝓘(e₁)` and
`z = 𝓘(X₁) + 𝓘(Y')` would give `s` = the sum of the four bit pairings. In every entropy cone `s`
exceeds that sum by at least `(5/3) log 2 - (3/4) log 3`, which is `0.478` bit: three of the bit
pairs are independent, and the fourth, `(e₂, X₁)`, has mutual information `(3/4) log 3 - log 2`
(`0.189` bit). -/
theorem carry_curvature :
    ⟪ModP.infoComp X bit2, ModP.infoComp X bit2'⟫ + ⟪ModP.infoComp X bit2, ModP.infoComp X bit1'⟫ +
        ⟪ModP.infoComp X bit1, ModP.infoComp X bit2'⟫ +
        ⟪ModP.infoComp X bit1, ModP.infoComp X bit1'⟫ + (5 / 3 * log 2 - 3 / 4 * log 3) ≤
      ⟪x X, z X⟫ := by
  have B (f g : ZMod 8 → ℕ) := ModP.pairing_le_mutualInfo (X := X) ModP.codingLemma f g
  simp only [ModP.pairing] at B
  have e2 : univ.entropy bit2 = log 2 := entropy_bit (by decide)
  have e1 : univ.entropy bit1 = log 2 := entropy_bit (by decide)
  have e2' : univ.entropy bit2' = log 2 := entropy_bit (by decide)
  have e1' : univ.entropy bit1' = log 2 := entropy_bit (by decide)
  have p21 : univ.entropy (fun e => (bit2 e, bit1' e)) = 2 * log 2 := entropy_pair_indep (by decide)
  have p12 : univ.entropy (fun e => (bit1 e, bit2' e)) = 2 * log 2 := entropy_pair_indep (by decide)
  have p11 : univ.entropy (fun e => (bit1 e, bit1' e)) = 2 * log 2 := entropy_pair_indep (by decide)
  have b22 := B bit2 bit2'
  have b21 := B bit2 bit1'
  have b12 := B bit1 bit2'
  have b11 := B bit1 bit1'
  rw [e2, e2', entropy_pair_bit2] at b22
  rw [e2, e1', p21] at b21
  rw [e1, e2', p12] at b12
  rw [e1, e1', p11] at b11
  have low := (carry_pairing_bounds (X := X)).1
  linarith

end CarryTriangle
