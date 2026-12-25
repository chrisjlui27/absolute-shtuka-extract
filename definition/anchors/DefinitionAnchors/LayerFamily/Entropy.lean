-- Copied from lsernau/abc-lean @ 6b1a33c, src/New/ModP/Family/Entropy.lean (Apache License 2.0; see that
-- repository's LICENSE and NOTICE). Changes (Dec 25 2026): namespace ModP -> ModPLayer, the field
-- `norm_point_sq` of `EntropyCone` deleted, a few lemmas renamed with a suffix L; only the first
-- section kept, with `norm_one_sq` replaced by `norm_one_sq_mul_log_two` and two new lemmas.
-- See README.md here and ../LayerRigidityZero.lean.
import DefinitionAnchors.LayerFamily.Lattice
import Lib.Analysis.TensorPowerTrick
import Lib.Probability.Resampling

/-!
# The squared norm of the information point is the entropy

This file justifies the name *entropy cone* and fixes all masses in the step *Digits*. `X` is an
entropy cone, with sum `∔`, and a local variable `Z` (a function of finitely many sites) has the
point `𝓘(Z) = info X Z`. On a finite set `Γ`, `infoComp X κ` is the family `E ↦ 𝓘(κ E)`, and `1` or
`𝓘[Γ]` is the family `𝓘 : E ↦ 𝓘(E)`. The mass of a family `y` is `⟪y, 𝓘⟫`.

Main result (`norm_info_sq`): `‖𝓘(Z)‖²` is the entropy `H(Z)`, in natural logarithms. For `Z`
uniform on `N` values, `‖𝓘(Z)‖²` grows with `N`, and its values at `N` and `N'` add up to that at
`N N'`; it is `log 2` for `N = 2` by an axiom, so it is `log N` (`norm_one_sq`). Any other `Z` is
`κ E` for a uniform `E`, and is reached through the *tables* of `κ`, the maps of `Γ` to itself that
keep each point in its fibre (`Table`). For `N = |Γ|`, counting gives
`log |tables| = N (log N - H(Z))`; with fibres of sizes `2` and `1` there are `4` tables, and
`H(Z) = log 3 - (2/3) log 2`. The bound `‖𝓘(Z)‖² ≤ H(Z)` comes from the Efron–Stein inequality, and
the reverse bound from subtracting `𝓘(Z)` from itself; see the two sections. Hence changes of small
entropy move points little (`dist_info_pair_le`). `New.Lift` and `New.Zeta` read this file.
-/

open Function Finset Real Discrete CatZeroCone
open Fintype (card)
open scoped NNReal RealInnerProductSpace

namespace ModPLayer

open ModP ModPLayer

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {α β γ Γ Δ : Type}
  [Fintype Γ] [Nonempty Γ] [Fintype Δ] [Nonempty Δ] {Z : SampleSpace → α} {Z' : SampleSpace → β}

/-! ### Functions of a uniform variable -/

/-- For uniform `E` we have `⟪𝓘(κ E), 𝓘(E)⟫ = ‖𝓘(κ E)‖ ^ 2`. -/
theorem inner_infoComp_one (κ : Γ → α) : ⟪infoComp X κ, 1⟫ = ‖infoComp X κ‖ ^ 2 := by
  obtain ⟨E, hE⟩ : ∃ E, Uniform E := ⟨_, uniform_uniformVariable Γ⟩
  suffices ⟪info X E, info X (κ ∘ E)⟫ = ‖info X (κ ∘ E)‖ ^ 2 by
    simpa [← infoComp_apply _ hE, ← CenteredFamily.one_apply hE, inner_comm]
  apply le_antisymm
  · -- The point `𝓘(κ E)` is on `κ E`, so it sees no more of `𝓘(E)` than of itself.
    grw [inner_comm, hE.inner_info_leL dependsOnVar_info (hE.dependsOnFinite.comp κ), inner_self]
  · exact norm_sq_le_inner_info hE.dependsOnFinite (.comp_left .rfl κ)

-- The family `E ↦ 𝓘(E)` on uniform variables with values in `Γ`.
local notation "𝓘[" Γ "]" => (1 : CenteredFamily X Γ)

/-! ### Uniform variables -/

open CenteredFamily in
/-- If `|Γ| ≤ |Δ|`, and `E`, `D` are uniform on `Γ`, `Δ`, then `‖𝓘(E)‖² ≤ ‖𝓘(D)‖²`. These are the
squared norms of the information families `1 = 𝓘[Γ]` and `1 = 𝓘[Δ]`. -/
theorem norm_one_sq_le_of_card_le (le : card Γ ≤ card Δ) : ‖𝓘[Γ]‖ ^ 2 ≤ ‖𝓘[Δ]‖ ^ 2 := by
  -- For an injection `f`, the restriction `r` of `𝓘[Δ]` along `f` absorbs `f E`, which determines
  -- `E`. So `r` lies above `𝓘[Γ]`, and it is no longer than `𝓘[Δ]`.
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le le
  obtain ⟨⟨_⟩, ⟨_⟩⟩ := And.intro (nonempty_commRing Γ) (nonempty_commRing Δ)
  let r := (𝓘[Δ]).restrict f
  have along : LeAlong f ((1 : ℝ≥0) • 1) r := by simpa using leAlong_joinAlong_left
  have above : (1 : ℝ≥0) • 𝓘[Γ] ≤ r := along.of_factorsThrough (f.injective.factorsThrough _)
  calc _ ≤ ‖r‖ ^ 2 := by simpa using norm_sq_le above
    _ ≤ _ := pow_le_pow_left₀ (CatZeroCone.norm_nonneg r) norm_restrict_le 2

/-- **The uniform case for every unit.** For `E` uniform among `N` values,
`‖𝓘(E)‖² · log 2 = ‖F(bit)‖² · log N`. Sernau's `norm_one_sq` is the case `‖F(bit)‖² = log 2`; the
proof is his, with the unit left as a variable. -/
theorem norm_one_sq_mul_log_two :
    ‖𝓘[Γ]‖ ^ 2 * log 2 = ‖EntropyCone.point X (.block 1 {(2, 0)})‖ ^ 2 * log (card Γ) := by
  -- Compare powers of `N` with powers of `2`.
  let Bit := Pattern {(2, 0)}
  have bit : ‖𝓘[Bit]‖ ^ 2 = ‖EntropyCone.point X (.block 1 {(2, 0)})‖ ^ 2 := by
    simp [Bit, ← CenteredFamily.norm_apply 1 (pattern _), uniform_pattern, info_pattern]
  have power {Γ : Type} [Fintype Γ] [Nonempty Γ] (k : ℕ) :
      ‖𝓘[Fin k → Γ]‖ ^ 2 = k * ‖𝓘[Γ]‖ ^ 2 := by
    -- The coordinates of a uniform vector are orthogonal.
    let E := uniformVariable (Fin k → Γ)
    have hE : Uniform E := uniform_uniformVariable _
    have sum : 𝓘[Fin k → Γ] E = coneSum univ fun i => 𝓘[Γ] (E · i) := by
      simp [hE, hE.apply, info_tuple hE]
    rw [← CenteredFamily.norm_apply _ E, sum, ← inner_self, CenteredFamily.inner_coneSum_apply hE]
    simp [inner_self]
  have mono {Γ Δ : Type} [Fintype Γ] [Nonempty Γ] [Fintype Δ] [Nonempty Δ] (k j : ℕ)
      (le : card Γ ^ k ≤ card Δ ^ j) : k * ‖𝓘[Γ]‖ ^ 2 ≤ j * ‖𝓘[Δ]‖ ^ 2 := by
    rw [← power, ← power]
    exact norm_one_sq_le_of_card_le (by simpa)
  have two : 1 < card Bit := by simp [Bit]
  have ratio : ‖𝓘[Γ]‖ ^ 2 * log (card Bit) = ‖𝓘[Bit]‖ ^ 2 * log (card Γ) :=
    mul_log_eq_mul_log_of_pow_le_pow Fintype.card_pos two mono mono
  have card2 : (card Bit : ℝ) = 2 := by simp [Bit]
  rwa [bit, card2] at ratio

/-- **A zero bit gives zero information points.** If `F(bit) = 0`, every family `E ↦ 𝓘(κ E)` is
zero: the family `𝓘` has norm `0` by `norm_one_sq_mul_log_two`, and `‖𝓘(κ E)‖² = ⟪𝓘(κ E), 𝓘⟫`. -/
theorem infoComp_eq_zero_of_bit (h : EntropyCone.point X (.block 1 {(2, 0)}) = 0) (κ : Γ → α) :
    infoComp X κ = 0 := by
  have log2 : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  have one : (1 : CenteredFamily X Γ) = 0 := by
    have eq := norm_one_sq_mul_log_two (X := X) (Γ := Γ)
    rw [h, CatZeroCone.norm_zero] at eq
    have zero : ‖(1 : CenteredFamily X Γ)‖ ^ 2 * log 2 = 0 := by rw [eq]; ring
    have sq : ‖(1 : CenteredFamily X Γ)‖ ^ 2 = 0 := (mul_eq_zero.1 zero).resolve_right log2
    exact CatZeroCone.norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 sq)
  have := inner_infoComp_one (X := X) κ
  rw [one, CatZeroCone.inner_zero_right] at this
  simpa using this.symm

/-- **Rigidity in a layer with zero bit.** If `F(bit) = 0`, then `𝓘(Z) = 0` for every local `Z`. -/
theorem info_eq_zero_of_bit (h : EntropyCone.point X (.block 1 {(2, 0)}) = 0) (hZ : DependsOnFinite Z) :
    info X Z = 0 := by
  obtain ⟨I, κ, rfl⟩ := hZ.exists_eq_comp_pattern
  have hT := uniform_pattern I
  rw [← CatZeroCone.norm_eq_zero, ← infoComp_apply _ hT, CenteredFamily.norm_apply,
    infoComp_eq_zero_of_bit h, CatZeroCone.norm_zero]

end ModPLayer
