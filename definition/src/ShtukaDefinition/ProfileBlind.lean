import ShtukaDefinition.Basic

/-!
# Profile-blind data have no Gaussian layer

A log volume is *profile-blind* if its value depends only on the shifts of the labels, not on their
profiles: it cannot tell the label `(x, β)` of the variable `X + β` from the label `(0, β)` of the
constant `β`. Schmidt's classical datum (`J v β = max_I ∑_{i ∈ I} βᵢ`, and its local versions with
`ord_𝔭 det v_I`) is profile-blind by definition.

Main result (`not_gaussianLayer_of_profileBlind`): **no profile-blind datum has a Gaussian layer.**
For a blind `J` the pair log volume `M r = J ((1 1); (x, 1), (0, r))` equals `J ((1 1); (0, 1), (0, r))`,
which is `1` for all `r ≤ 1` by the first rule of a log volume alone: the second column, of shift
`r ≤ 1`, is dominated by the first (`pairLogVolume_const`). So `M 0 - M (-5) = 0 < exp (-5)`.

So among the fields of the candidate Definition the Gaussian layer is the only one that asks `J` to
see the Gaussian variables; together with the rest of `SchmidtDatum` it is the whole of the
non-constructive content.
-/

open NumberField IsDedekindDomain Discrete ValuedModule Gaussian Matrix
open scoped NNReal

noncomputable section

namespace ShtukaDefinition

variable {O : Type} [CommRing O]

/-- A log volume that sees only the shifts of the labels. -/
def ProfileBlind (f : LogVolume O Label) : Prop :=
  ∀ ⦃ρ κ : Type⦄ [Fintype ρ] [Fintype κ] (v : Matrix ρ κ O) (p : κ → Label),
    f v p = f v fun i => (0, (p i).2)

/-- **The pair log volume of two constants.** For every convex log volume and `r ≤ β`,
`J ((1 1); (0, β), (0, r)) = β`: the constant column of shift `r` adds nothing. The proof uses only
the first rule of a log volume, twice, and the value `β` on the identity. -/
theorem pairLogVolume_const (J : ConvexLogVolume O) {β r : ℝ} (hr : r ≤ β) :
    J.toLogVolume.pairLogVolume ((0 : PartitionProfile), β) r = β := by
  classical
  let a : Unit → Label := fun _ => (0, β)
  let a' : Unit ⊕ Unit → Label := Sum.elim (fun _ => ((0 : PartitionProfile), β)) fun _ => (0, r)
  have hone : J.vol (1 : Matrix Unit Unit O) a = β := by
    simp [J.one, a]
  have surj1 : (1 : Matrix Unit Unit O).mulVec.Surjective := fun y => ⟨y, by simp⟩
  have surjB : (1 : Matrix Unit Unit O).bordered.mulVec.Surjective :=
    Matrix.bordered_mulVec_surjective _
  apply le_antisymm
  · -- The bordered row is `1 * 1 * θ` for the row `θ = (1 1)`, which respects the labels.
    let θ : Matrix Unit (Unit ⊕ Unit) O := Matrix.of fun _ _ => 1
    have resp : θ.RespectsLabels a' a := by
      intro i j _
      rcases j with j | j
      · exact le_rfl
      · exact ⟨le_rfl, hr⟩
    have eq : (1 : Matrix Unit Unit O) * 1 * θ = (1 : Matrix Unit Unit O).bordered := by
      ext i j
      rcases j with j | j <;> simp [θ, Matrix.bordered, Matrix.fromCols, Matrix.mul_apply]
    have := J.mul_mul_le (1 : Matrix Unit Unit O) (v := 1) θ resp rfl surj1 (by rw [eq]; exact surjB)
    rw [eq] at this
    unfold LogVolume.pairLogVolume
    simpa [hone, a'] using this
  · -- The identity is `1 * (1 1) * θ` for the column `θ = (1, 0)ᵀ`.
    let θ : Matrix (Unit ⊕ Unit) Unit O := Matrix.of fun i _ => Sum.elim (fun _ => 1) (fun _ => 0) i
    have resp : θ.RespectsLabels a a' := by
      intro i j h
      rcases i with i | i
      · exact le_rfl
      · exact absurd rfl h
    have eq : (1 : Matrix Unit Unit O) * (1 : Matrix Unit Unit O).bordered * θ = 1 := by
      ext i j
      simp [θ, Matrix.bordered, Matrix.mul_apply, Matrix.fromCols, Fintype.sum_sum_type]
    have := J.mul_mul_le (1 : Matrix Unit Unit O) (v := (1 : Matrix Unit Unit O).bordered) θ resp
      rfl surjB (by rw [eq]; exact surj1)
    rw [eq, hone] at this
    unfold LogVolume.pairLogVolume
    simpa [a'] using this

/-- A profile of variance `12`: the coefficient `√(12 / log 2)` at a site with two symbols. -/
theorem exists_siteVariance_eq_twelve : ∃ ξ : Site →₀ ℝ, siteVariance ξ = 12 := by
  refine ⟨Finsupp.single (2, 0) (√(12 / Real.log 2)), ?_⟩
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  simp only [siteVariance, Finsupp.sum_single_index, zero_pow two_ne_zero, zero_mul]
  rw [Real.sq_sqrt (by positivity)]
  norm_num

variable {K : Type} [Field K] [NumberField K]

/-- **Profile-blind data have no Gaussian layer.** In particular Schmidt's classical datum, which
ignores the profiles, satisfies every field of `SchmidtDatum` that it satisfies (all of them, on
paper) but not the Gaussian layer. -/
theorem not_gaussianLayer_of_profileBlind (D : SchmidtDatum K)
    (blind : ProfileBlind D.J.toLogVolume) : ¬ D.GaussianLayer := by
  intro layer
  obtain ⟨ξ, hξ⟩ := exists_siteVariance_eq_twelve
  have key := layer 1 ξ hξ
  have blind_pair (r : ℝ) : D.J.toLogVolume.pairLogVolume (frame 1 (ξ, 1)) r =
      D.J.toLogVolume.pairLogVolume ((0 : PartitionProfile), 1) r := by
    unfold LogVolume.pairLogVolume
    rw [blind, blind (p := Sum.elim (fun _ => ((0 : PartitionProfile), (1 : ℝ))) fun _ => (0, r))]
    congr 1
    funext i
    rcases i with i | i <;> rfl
  simp only [blind_pair, pairLogVolume_const D.J (show (0 : ℝ) ≤ 1 by norm_num),
    pairLogVolume_const D.J (show (-5 : ℝ) ≤ 1 by norm_num), sub_self] at key
  exact (Real.exp_pos _).not_ge key

end ShtukaDefinition
