import Step6Map.E1E2Own

/-!
# The Schmidt law from step 6, with our own E1 and E2

Same statement as `Step6Map.schmidt_law`; the proof now uses `Own.globalDefect_eq_zero_of_leftInverse` (E1) and
`Own.globalDefect_mul_le` (E2, subadditive form) instead of the release's image-defect rules, and our own
graph identities. The step-6 axioms `d.rationalImage`, `d.cut`, `d.nonpos`, `d.summable` are used as hypotheses
(structure fields).
-/

noncomputable section

namespace Step6Map.Own

open ArithmeticProofFramework ArithmeticGaussianGeometry SubmoduleSystem Matrix

variable {A : ArithmeticGaussianGeometry} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false

theorem firstProjection_graph' (p : Matrix ι κ ℤ) (S : A.M.Sub κ) :
    firstProjection (rationalImage (graphMatrix p) S) = rationalImage p S := by
  show (S.map (intMatrixCast ℚ (graphMatrix p))).map (intMatrixCast ℚ (projLeftMatrix ι κ)) = S.map (intMatrixCast ℚ p)
  rw [← map_mul, ← castMul, projLeft_mul_graphMatrix]

theorem aa_inclRight (x : κ → A.M.W) :
    arithmeticAction A.M.W (intMatrixCast ℚ (inclRightMatrix ι κ)) x = Sum.elim (fun _ => 0) x := by
  classical
  funext j
  rw [aa_apply]
  cases j with
  | inl i => simp [inclRightMatrix]
  | inr k => simp [inclRightMatrix]

theorem flat_graph' (p : Matrix ι κ ℤ) (S : A.M.Sub κ) :
    flat (rationalImage (graphMatrix p) S) = restrictedKernel p S := by
  refine Subtype.ext (Submodule.ext fun y => ?_)
  show _ ∈ Submodule.comap _ (Submodule.map _ _) ↔ y ∈ S.1 ⊓ Submodule.comap _ ⊥
  simp only [Submodule.mem_comap, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_bot]
  rw [intMatrixCast_graphMatrix, aa_inclRight]
  constructor
  · rintro ⟨x, hx, e⟩
    have e₁ : x = y := funext fun k => by
      simpa [arithmeticActionEqElimRows, arithmeticActionEqOne] using congrFun e (Sum.inr k)
    have e₂ : (arithmeticAction A.M.W (intMatrixCast ℚ p)) x = 0 := funext fun i => by
      simpa [arithmeticActionEqElimRows, arithmeticActionEqOne] using congrFun e (Sum.inl i)
    subst e₁
    exact ⟨hx, e₂⟩
  · rintro ⟨hy, hy'⟩
    refine ⟨y, hy, ?_⟩
    rw [arithmeticActionEqElimRows, arithmeticActionEqOne, hy']
    rfl

variable (d : ArakelovDegree A)

/-- **The Schmidt law from step 6**, through our own image-defect rules. -/
theorem schmidt_law_own (S : A.M.Sub κ) (hS : A.IsStepGenerated S) (p : Matrix ι κ ℤ) :
    d.deg S + A.globalImageDefect p S - schmidtSize p S ≤ d.deg (restrictedKernel p S) := by
  have hG : A.IsStepGenerated (rationalImage (graphMatrix p) S) := SubmoduleSystem.GeneratedBy.map _ hS
  have himg := d.rationalImage (graphMatrix p) S hS (graphMatrix_mulVec_injective p)
  rw [globalDefect_eq_zero_of_leftInverse (graphLeftInverse_mul p)] at himg
  have hcut : d.deg (rationalImage (graphMatrix p) S) +
      A.globalImageDefect (projLeftMatrix ι κ) (rationalImage (graphMatrix p) S) -
        (Fintype.card (ι ⊕ κ) : ℝ) * Real.log 2 ≤
      d.deg (restrictedKernel p S) + d.deg (rationalImage p S) := by
    have h := d.cut _ hG
    erw [firstProjection_graph', flat_graph'] at h
    exact h
  have hcomp := globalDefect_mul_le d hS (projLeftMatrix ι κ) (graphMatrix p)
  rw [projLeft_mul_graphMatrix, globalDefect_eq_zero_of_leftInverse (graphLeftInverse_mul p), add_zero] at hcomp
  have hpS : d.deg (rationalImage p S) ≤ 0 := d.nonpos _ (SubmoduleSystem.GeneratedBy.map _ hS)
  unfold schmidtSize
  linarith

end Step6Map.Own
