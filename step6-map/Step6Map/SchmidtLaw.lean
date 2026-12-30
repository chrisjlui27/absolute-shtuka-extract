import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.DegBound2

/-!
# Step 6 → the AdelicModel's height package (Schmidt law)

For an `ArakelovDegree d` on an `ArithmeticGaussianGeometry A` (Alpöge's release, step 6), put `η = −deg`.
Then `η` satisfies, on step-generated subspaces, the laws of gln's `SubspaceHeight`
(`GaussianModel/AbcAndZeta/Model/Adelic/Degree/SubspaceHeight.lean` @9924a353b):

* `nonneg`      : `0 ≤ η S`                                   (from `d.nonpos`)
* `directSum`   : `η (S ⊕ S') = η S + η S'`                   (from `d.directSum`)
* `infKer_add_le` (Schmidt law), for every integer matrix `p`:
  `η (S ⊓ ker p) + Δ^im(p, S) ≤ η S + size(p, S)`            (from `d.rationalImage` on the graph of `p`,
                                                                `d.cut`, `d.nonpos`, and the release's
                                                                composition rule for image defects)
* `top_le`      : `η ⊤ ≤ |ι| log 2`                            (from `deg ⊤ = 0`)
* invariance under the geometry's action                       (from `d.act`)

Differences from gln's statement, all recorded in `HeightPackage`'s docstring: the base field is `ℚ`; gln's
truncated index `L.index s n p A` (finitely many primes, depth `n`) is replaced by the full global image defect,
which is a sum of nonnegative local terms and so bounds every truncation; gln's `hadamardSize p` is replaced by the
explicit `schmidtSize p S`, which depends on `rank S ≤`… only through `rank S`.
-/

noncomputable section

namespace Step6Map

open ArithmeticProofFramework ArithmeticGaussianGeometry MatrixDegreeCalculus SubmoduleSystem.Sub Matrix

variable {A : ArithmeticGaussianGeometry} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The graph `x ↦ (p x, x)` of an integer matrix. -/
def graphMatrix [DecidableEq κ] (p : Matrix ι κ ℤ) : Matrix (ι ⊕ κ) κ ℤ := Matrix.fromRows p 1

/-- The size term of the Schmidt law obtained from step 6. -/
def schmidtSize [DecidableEq κ] (p : Matrix ι κ ℤ) (S : A.M.Sub κ) : ℝ :=
  FiniteMassSubmoduleSystem.rank S * Real.log (maxEntryNatAbs (graphMatrix p)) +
    logRowSupportCost (graphMatrix p) + Fintype.card (ι ⊕ κ) * Real.log 2

/-- gln's `SubspaceHeight` laws, transcribed onto the step-generated subspaces of an
`ArithmeticGaussianGeometry` over `ℚ` (index = full global image defect, size = `schmidtSize`). -/
structure HeightPackage (A : ArithmeticGaussianGeometry) where
  η : ∀ {ι : Type} [Fintype ι], A.M.Sub ι → ℝ
  nonneg : ∀ {ι : Type} [Fintype ι] (S : A.M.Sub ι), A.IsStepGenerated S → 0 ≤ η S
  directSum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ),
    A.IsStepGenerated S → A.IsStepGenerated S' → η (directSumSubspace S S') = η S + η S'
  infKer_add_le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (S : A.M.Sub κ),
    A.IsStepGenerated S → ∀ p : Matrix ι κ ℤ,
      η (restrictedKernel p S) + A.globalImageDefect p S ≤ η S + schmidtSize p S
  top_le : ∀ (ι : Type) [Fintype ι], η (⊤ : A.M.Sub ι) ≤ Fintype.card ι * Real.log 2
  act : ∀ g {ι : Type} [Fintype ι] (S : A.M.Sub ι), A.IsStepGenerated S →
    η ((A.act.hom g).app ι S) = η S

variable [DecidableEq κ]
set_option linter.unusedSectionVars false

theorem graphMatrix_mulVec_injective (p : Matrix ι κ ℤ) : Function.Injective (graphMatrix p).mulVec := by
  intro v w h
  have h2 := congrArg (fun x : ι ⊕ κ → ℤ => fun k => x (.inr k)) h
  simpa [graphMatrix, Matrix.fromRows_mulVec] using h2

theorem projLeft_mul_graphMatrix (p : Matrix ι κ ℤ) : projLeftMatrix ι κ * graphMatrix p = p := by
  ext i k
  simp [graphMatrix, projLeftMatrix, Matrix.mul_apply]

/-- The left inverse `(x, y) ↦ y` of the graph. -/
def graphLeftInverse (ι κ : Type) [DecidableEq κ] : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols 0 1

theorem graphLeftInverse_mul (p : Matrix ι κ ℤ) : graphLeftInverse ι κ * graphMatrix p = 1 := by
  simp [graphLeftInverse, graphMatrix, Matrix.fromCols_mul_fromRows]

theorem firstProjection_graph (p : Matrix ι κ ℤ) (S : A.M.Sub κ) :
    firstProjection (rationalImage (graphMatrix p) S) = rationalImage p S := by
  rw [firstProjection, ← rationalImage, ← evalDistinctIdentity, projLeft_mul_graphMatrix]

theorem intMatrixCast_graphMatrix (p : Matrix ι κ ℤ) :
    intMatrixCast ℚ (graphMatrix p) = Matrix.fromRows (intMatrixCast ℚ p) 1 := by
  ext (i | k) k' <;> simp [graphMatrix, intMatrixCast, Matrix.one_apply]

theorem arithmeticActionEqElimRows {μ : Type} [Fintype μ] (s : Matrix ι μ ℚ) (t : Matrix κ μ ℚ)
    (x : μ → A.M.W) : arithmeticAction A.M.W (Matrix.fromRows s t) x =
      Sum.elim (arithmeticAction A.M.W s x) (arithmeticAction A.M.W t x) := by
  funext k; cases k <;> rfl

omit [Fintype ι] in
theorem arithmeticActionEqOne (x : κ → A.M.W) : arithmeticAction A.M.W (1 : Matrix κ κ ℚ) x = x := by
  funext k
  show ∑ i, (1 : Matrix κ κ ℚ) k i • x i = x k
  simp [Matrix.one_apply]

theorem flat_graph (p : Matrix ι κ ℤ) (S : A.M.Sub κ) :
    flat (rationalImage (graphMatrix p) S) = restrictedKernel p S := by
  refine aEqB fun y => ?_
  show _ ∈ Submodule.comap _ (Submodule.map _ _) ↔ y ∈ S.1 ⊓ Submodule.comap _ ⊥
  simp only [Submodule.mem_comap, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_bot]
  rw [intMatrixCast_graphMatrix, MatrixDegreeCalculus.arithmeticActionCastRingHom]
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

variable (d : ArakelovDegree A)

/-- **The Schmidt law from step 6.** -/
theorem schmidt_law (S : A.M.Sub κ) (hS : A.IsStepGenerated S) (p : Matrix ι κ ℤ) :
    d.deg S + A.globalImageDefect p S - schmidtSize p S ≤ d.deg (restrictedKernel p S) := by
  have hG := subInProof_16 (intMatrixCast ℚ (graphMatrix p)) hS
  have himg := d.rationalImage (graphMatrix p) S hS (graphMatrix_mulVec_injective p)
  simp only [globalImageDefect_eq_zero_of_leftInverse (graphLeftInverse_mul p)] at himg
  have hcut : d.deg (rationalImage (graphMatrix p) S) +
      A.globalImageDefect (projLeftMatrix ι κ) (rationalImage (graphMatrix p) S) -
        (Fintype.card (ι ⊕ κ) : ℝ) * Real.log 2 ≤
      d.deg (restrictedKernel p S) + d.deg (rationalImage p S) := by
    have h := d.cut _ hG
    erw [firstProjection_graph, flat_graph] at h
    exact h
  have hcomp := globalImageDefect_comp_add_restrictedKernel d hS (projLeftMatrix ι κ) (graphMatrix p)
  simp only [projLeft_mul_graphMatrix, globalImageDefect_eq_zero_of_leftInverse (graphLeftInverse_mul p),
    add_zero] at hcomp
  have hpS : d.deg (rationalImage p S) ≤ 0 := d.nonpos _ (subInProof_16 (intMatrixCast ℚ p) hS)
  unfold schmidtSize
  linarith

/-- Step 6's degree gives gln's height package: `η = −deg`. -/
def ofArakelovDegree : HeightPackage A where
  η S := - d.deg S
  nonneg S hS := neg_nonneg.2 (d.nonpos S hS)
  directSum S S' hS hS' := by rw [d.directSum S S' hS hS']; ring
  infKer_add_le S hS p := by linarith [schmidt_law d S hS p]
  top_le ι _ := by
    rw [MatrixDegreeCalculus.degEqZero_2 d, neg_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
  act := fun g _ _ S hS => by rw [d.act g S hS]

end Step6Map
