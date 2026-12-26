import New.Model.Gaussian.Model.Rotation

/-! Referee check: the filtrations of one frame of any Gaussian model form a flat set, hence
their steps lie in one distributive sublattice. -/

open Discrete Discrete.PartitionProfile CatZeroCone
open scoped RealInnerProductSpace

variable {K : Type} [Field K] (G : GaussianModel K)

theorem GaussianModel.isFlat_frame :
    IsFlat (Set.range fun ξ : Site →₀ ℝ => G.filtration (ofCoeffs ξ)) := by
  let f := fun ξ : Site →₀ ℝ => G.filtration (ofCoeffs ξ)
  have add : ∀ a b, f (a + b) = f a ∔ f b := G.filtration_ofCoeffs_add
  refine isFlat_range ⟨0, by simpa [ofCoeffs_zero] using G.filtration_zero⟩ (· + ·) fun a b c => ?_
  have sup : ⟪f a, f b⟫ + ⟪f a, f c⟫ ≤ ⟪f a, f (b + c)⟫ := by
    rw [add]; exact inner_add_inner_le _ _ _
  have neg : ⟪f a, f (-c)⟫ = -⟪f a, f c⟫ :=
    (splits_map_neg f add a c).inner_eq_neg (isOpposite_map_neg f add c)
  have sub : ⟪f a, f (b + c)⟫ + ⟪f a, f (-c)⟫ ≤ ⟪f a, f b⟫ := by
    have h := inner_add_inner_le (f a) (f (b + c)) (f (-c))
    rwa [← add, add_neg_cancel_right] at h
  show ⟪f a, f (b + c)⟫ = _
  linarith

theorem GaussianModel.exists_distributive_frame :
    ∃ D : Sublattice (G.M.Sub Unit), D.IsDistributive ∧
      ∀ ξ : Site →₀ ℝ, (G.filtration (ofCoeffs ξ)).StepsIn D := by
  obtain ⟨D, hD, -, h⟩ := (G.isFlat_frame).exists_isDistributive
  exact ⟨D, hD, fun ξ => h _ ⟨ξ, rfl⟩⟩

#print axioms GaussianModel.exists_distributive_frame
