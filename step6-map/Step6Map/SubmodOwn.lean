import Step6Map.SchmidtOwn

/-!
# Step 6.B, submodularity with defect, through our own image-defect rules

Release: `MatrixDegreeCalculus.degBoundInProof` (`DegBound2.lean`):
`deg S + deg S' + Δ^im([1 1], S ⊕ S') − 4|ι| ≤ deg (S ⊔ S') + deg (S ⊓ S')`.

The proof is the Schmidt-law pattern with the shear `g = [[1, 1], [0, 1]]` on `S ⊕ S'` in place of the graph:
`g` has the left inverse `[[1, −1], [0, 1]]`, so its image defect is 0 (E1) and the step-6 axiom `rationalImage`
gives `deg (S ⊕ S') − rowCost g ≤ deg (g (S ⊕ S'))` (entries of size ≤ 1); the axiom `cut` on `g (S ⊕ S')`
splits it into its first projection `S ⊔ S'` and its flat `S ⊓ S'`; E2 turns the cut's defect `Δ(projLeft, g X)`
into `Δ(projLeft · g, X) = Δ([1 1], X)`. Constants: `rowCost g ≤ |ι| (log 3 + log 2)` and the cut's `2|ι| log 2`, in
all `|ι| log 24 ≤ |ι| · 5 log 2 < 4 |ι|`.
-/

noncomputable section

namespace Step6Map.Own

open ArithmeticProofFramework ArithmeticGaussianGeometry SubmoduleSystem Matrix

variable {A : ArithmeticGaussianGeometry} {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false

/-- The shear `(a, b) ↦ (a + b, b)`. -/
def shear (ι : Type) [DecidableEq ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 1 0 1

theorem shear_leftInverse : fromBlocks (1 : Matrix ι ι ℤ) (-1) 0 1 * shear ι = 1 := by
  simp [shear, fromBlocks_multiply]

theorem projLeft_mul_shear : projLeftMatrix ι ι * shear ι = fromCols 1 1 := by
  ext k (i | i) <;> simp [shear, mul_apply, projLeftMatrix]

theorem aa_shear (x : ι ⊕ ι → A.M.W) :
    arithmeticAction A.M.W (intMatrixCast ℚ (shear ι)) x =
      Sum.elim ((fun i => x (.inl i)) + fun i => x (.inr i)) fun i => x (.inr i) := by
  funext k
  rw [aa_apply]
  cases k <;> simp [shear, Fintype.sum_sum_type, Matrix.one_apply]

theorem aa_fromCols (x : ι ⊕ ι → A.M.W) :
    arithmeticAction A.M.W (intMatrixCast ℚ (fromCols (1 : Matrix ι ι ℤ) 1)) x =
      (fun i => x (.inl i)) + fun i => x (.inr i) := by
  funext k
  rw [aa_apply]
  simp [Fintype.sum_sum_type, Matrix.one_apply]

theorem aa_sel_inl {κ : Type} [Fintype κ] (x : ι ⊕ κ → A.M.W) :
    arithmeticAction A.M.W (selImpl ℚ (Sum.inl : ι → ι ⊕ κ)) x = fun i => x (.inl i) := by
  funext k
  rw [aa_apply]
  simp [selImpl]

theorem aa_sel_inr {κ : Type} [Fintype κ] (x : ι ⊕ κ → A.M.W) :
    arithmeticAction A.M.W (selImpl ℚ (Sum.inr : κ → ι ⊕ κ)) x = fun i => x (.inr i) := by
  funext k
  rw [aa_apply]
  simp only [selImpl, Fintype.sum_sum_type, ite_smul, one_smul, zero_smul, reduceCtorEq, ite_false,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single k (fun b _ hb => if_neg fun h => hb (Sum.inr_injective h)) (by simp), if_pos rfl]

theorem directSum_stepGenerated {κ : Type} [Fintype κ] {S : A.M.Sub ι} {S' : A.M.Sub κ} (hS : A.IsStepGenerated S)
    (hS' : A.IsStepGenerated S') : A.IsStepGenerated (directSumSubspace S S') := by
  have e : directSumSubspace S S' =
      S.comap (selImpl ℚ (Sum.inl : ι → ι ⊕ κ)) ⊓ S'.comap (selImpl ℚ (Sum.inr : κ → ι ⊕ κ)) := by
    refine Subtype.ext (Submodule.ext fun x => ?_)
    show x ∈ ArithmeticProofFramework.directSum S.1 S'.1 ↔ _ ∈ S.1 ∧ _ ∈ S'.1
    rw [aa_sel_inl, aa_sel_inr]
    rfl
  rw [e]
  exact SubmoduleSystem.GeneratedBy.inf (SubmoduleSystem.GeneratedBy.comap _ hS) (SubmoduleSystem.GeneratedBy.comap _ hS')

theorem firstProjection_shear (S S' : A.M.Sub ι) :
    firstProjection (rationalImage (shear ι) (directSumSubspace S S')) = S ⊔ S' := by
  show ((directSumSubspace S S').map (intMatrixCast ℚ (shear ι))).map (intMatrixCast ℚ (projLeftMatrix ι ι)) = S ⊔ S'
  rw [← map_mul, ← castMul, projLeft_mul_shear]
  refine Subtype.ext (Submodule.ext fun y => ?_)
  show y ∈ Submodule.map _ _ ↔ y ∈ S.1 ⊔ S'.1
  rw [Submodule.mem_map, Submodule.mem_sup]
  constructor
  · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
    exact ⟨_, hx₁, _, hx₂, (aa_fromCols x).symm⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, aa_fromCols _⟩

theorem flat_shear (S S' : A.M.Sub ι) :
    flat (rationalImage (shear ι) (directSumSubspace S S')) = S ⊓ S' := by
  refine Subtype.ext (Submodule.ext fun y => ?_)
  show _ ∈ Submodule.comap _ (Submodule.map _ _) ↔ y ∈ S.1 ⊓ S'.1
  rw [Submodule.mem_comap, Submodule.mem_map, Submodule.mem_inf, aa_inclRight]
  constructor
  · rintro ⟨x, ⟨hx₁, hx₂⟩, e⟩
    rw [aa_shear] at e
    have e₁ : ((fun i => x (.inl i)) + fun i => x (.inr i)) = 0 := funext fun i => congrFun e (.inl i)
    have e₂ : (fun i => x (.inr i)) = y := funext fun i => congrFun e (.inr i)
    have hneg : (fun i => x (.inl i)) = -y := by rw [← e₂]; exact eq_neg_of_add_eq_zero_left e₁
    refine ⟨?_, e₂ ▸ hx₂⟩
    have := S.1.neg_mem (show (fun i => x (.inl i)) ∈ S.1 from hx₁)
    rwa [hneg, neg_neg] at this
  · rintro ⟨h, h'⟩
    refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem h, h'⟩, ?_⟩
    rw [aa_shear]
    funext k
    cases k <;> simp

theorem shear_entries : ∀ k i, (shear ι k i).natAbs ≤ 1 := by
  rintro (k | k) (i | i) <;> by_cases h : k = i <;> simp [shear, h]

theorem log_maxEntry_shear : Real.log (maxEntryNatAbs (shear ι)) ≤ 0 := by
  have h : maxEntryNatAbs (shear ι) ≤ 1 := Finset.sup_le fun p _ => shear_entries p.1 p.2
  exact Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast h)

theorem rowCost_shear : logRowSupportCost (shear ι) ≤ Fintype.card ι * Real.log 3 + Fintype.card ι * Real.log 2 := by
  classical
  delta logRowSupportCost
  rw [Fintype.sum_sum_type]
  refine add_le_add ?_ ?_
  · rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun k _ => Real.log_le_log (by positivity) ?_
    have hc : (Finset.univ.filter fun i => shear ι (.inl k) i ≠ 0).card ≤ 2 := by
      refine (Finset.card_le_card (t := {.inl k, .inr k}) fun i hi => ?_).trans Finset.card_le_two
      have hi' := (Finset.mem_filter.1 hi).2
      rcases i with i | i <;> by_cases h : k = i <;> simp_all [shear]
    have : ((Finset.univ.filter fun i => shear ι (.inl k) i ≠ 0).card : ℝ) ≤ 2 := by exact_mod_cast hc
    linarith
  · rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun k _ => Real.log_le_log (by positivity) ?_
    have hc : (Finset.univ.filter fun i => shear ι (.inr k) i ≠ 0).card ≤ 1 := by
      refine (Finset.card_le_card (t := {.inr k}) fun i hi => ?_).trans (Finset.card_singleton _).le
      have hi' := (Finset.mem_filter.1 hi).2
      rcases i with i | i <;> by_cases h : k = i <;> simp_all [shear]
    have : ((Finset.univ.filter fun i => shear ι (.inr k) i ≠ 0).card : ℝ) ≤ 1 := by exact_mod_cast hc
    linarith

theorem shear_mulVec_injective : Function.Injective (shear ι).mulVec := fun v w h => by
  have := congrArg (fromBlocks (1 : Matrix ι ι ℤ) (-1) (0 : Matrix ι ι ℤ) 1).mulVec h
  simpa [Matrix.mulVec_mulVec, shear_leftInverse] using this

variable (d : ArakelovDegree A)

/-- **Step 6.B, submodularity with defect** (release `MatrixDegreeCalculus.degBoundInProof`), via our E1, E2. -/
theorem submodularity_own {S S' : A.M.Sub ι} (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') :
    d.deg S + d.deg S' + A.globalImageDefect (fromCols (1 : Matrix ι ι ℤ) 1) (directSumSubspace S S') -
        4 * Fintype.card ι ≤ d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  have hX := directSum_stepGenerated hS hS'
  have hG : A.IsStepGenerated (rationalImage (shear ι) (directSumSubspace S S')) := SubmoduleSystem.GeneratedBy.map _ hX
  have himg := d.rationalImage (shear ι) _ hX shear_mulVec_injective
  rw [globalDefect_eq_zero_of_leftInverse shear_leftInverse, d.directSum _ _ hS hS'] at himg
  have hcut := d.cut _ hG
  erw [firstProjection_shear, flat_shear] at hcut
  have hcomp := globalDefect_mul_le d hX (projLeftMatrix ι ι) (shear ι)
  rw [projLeft_mul_shear, globalDefect_eq_zero_of_leftInverse shear_leftInverse, add_zero] at hcomp
  have hrank : 0 ≤ FiniteMassSubmoduleSystem.rank (directSumSubspace S S') := ENNReal.toReal_nonneg
  have hmax := mul_nonpos_of_nonneg_of_nonpos hrank (log_maxEntry_shear (ι := ι))
  have hrow := rowCost_shear (ι := ι)
  have hcard : (Fintype.card (ι ⊕ ι) : ℝ) = 2 * Fintype.card ι := by rw [Fintype.card_sum]; push_cast; ring
  have h3 : Real.log 3 ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]; exact Real.log_le_log (by norm_num) (by norm_num)
  have h2 := Real.log_two_lt_d9
  have hι : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rw [hcard] at hcut
  nlinarith

end Step6Map.Own
