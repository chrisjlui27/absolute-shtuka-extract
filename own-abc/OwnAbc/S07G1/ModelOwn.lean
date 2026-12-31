import OwnAbc.S07G1.DigitOwn

/-!
# Gaussian groundwork G7i: operations of the digit model, through our homogeneity and linear-form uniformity

`D.weightedFiltration γ e` for a uniform digit `e` is the weighted projective model's filtration at the first basis
vector, moved by the renaming that carries the first coordinate digit to `e` (`model_at`). The model then supplies
sums, scaling and the pairing integral.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace OwnAbc.S07G1.ModelOwn
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry MeasureTheory
open OwnAbc.S07G1.UnifOwn OwnAbc.S07G1.ProbOwn OwnAbc.S07G1.DigitOwn
open RadialMetricAction
open scoped NNReal

variable {p : ℕ} [Fact p.Prime]

theorem one_bdd : IsBoundedWeight p 1 := IsBoundedWeight.const 1

theorem e0_ne : ArithmeticProofFramework.ResidueGeometry.e p 0 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero

/-- A nonzero linear form in the coordinate digits is uniform (ours; release `linearIndependentUniqueIffLinear`). -/
theorem linearForm_uniform (ι : ℕ ↪ ℕ) {d : ℕ →₀ ZMod p} (hd : d ≠ 0) : IsUniformLocal (linearForm p ι d) :=
  uniform_equiv (linearForms_own ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd)) (Equiv.funUnique Unit _)

/-- Moving a model moves its filtrations (ours; release `WeightedProjectiveModel.moveIdentity_6`). -/
theorem move_F {W : ResidueGaussianGeometry p} (B : WeightedProjectiveModel p W.M) (g : mixedRenamingGroup)
    (γ : ℝ → ℝ≥0) (d : FpSpace p) : (B.move g).F γ d = g • B.F γ d := by
  classical
  by_cases h : IsBoundedWeight p γ
  · show (if h : IsBoundedWeight p γ then FiniteMassSubmoduleSystem.mapFiltration ((W.act.hom g).comp B.φ) _ ((B.B.ofWeight ⟨γ, h⟩).F d) else 0) =
      W.actFiltration g (if h : IsBoundedWeight p γ then FiniteMassSubmoduleSystem.mapFiltration B.φ (B.rank_app Unit) ((B.B.ofWeight ⟨γ, h⟩).F d) else 0)
    rw [dif_pos h, dif_pos h]
    rfl
  · show (if h : IsBoundedWeight p γ then FiniteMassSubmoduleSystem.mapFiltration ((W.act.hom g).comp B.φ) _ ((B.B.ofWeight ⟨γ, h⟩).F d) else 0) =
      W.actFiltration g (if h : IsBoundedWeight p γ then FiniteMassSubmoduleSystem.mapFiltration B.φ (B.rank_app Unit) ((B.B.ofWeight ⟨γ, h⟩).F d) else 0)
    rw [dif_neg h, dif_neg h]
    exact (W.existsFilter g).symm

variable {W : ResidueGaussianGeometry p} (D : PrimeDigitModel W) {γ γ' : ℝ → ℝ≥0} {e : MixedSampleSpace → ZMod p}

/-- **A uniform digit's weighted filtration is a model filtration** (ours; release `natDegreeEqAlgebraMap`). -/
theorem model_at (he : IsUniformLocal e) : ∃ B : WeightedProjectiveModel p W.M, B.m = D.m ∧
    ∀ {γ}, IsBoundedWeight p γ → D.weightedFiltration γ e = B.F γ (ArithmeticProofFramework.ResidueGeometry.e p 0) := by
  have uL := linearForm_uniform (p := p) (.refl ℕ) e0_ne
  obtain ⟨g, hg⟩ := conj_own uL.1 he.1 fun c => (uL.2 c).trans (he.2 c).symm
  refine ⟨(D.B (.refl ℕ)).move g, D.m_B _, fun {γ} hγ => ?_⟩
  rw [move_F, D.link _ γ _ hγ e0_ne, D.eqv γ hγ g _ uL, hg]

theorem smul_own (hγ : IsBoundedWeight p γ) (he : IsUniformLocal e) (c : ℝ≥0) :
    D.weightedFiltration (c • γ) e = c • D.weightedFiltration γ e := by
  obtain ⟨B, -, hB⟩ := model_at D he
  rw [hB hγ, hB (hγ.smul c), B.smulEq hγ c e0_ne]

theorem add_own (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') (he : IsUniformLocal e) :
    D.weightedFiltration (γ + γ') e = D.weightedFiltration γ e ⊞₂ D.weightedFiltration γ' e := by
  obtain ⟨B, -, hB⟩ := model_at D he
  rw [hB hγ, hB hγ', hB (hγ.add hγ'), B.addIdentity_13 hγ hγ' e0_ne]

theorem pairing_own (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') (he : IsUniformLocal e) :
    conePairing (D.weightedFiltration γ e) (D.weightedFiltration γ' e) = ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m := by
  obtain ⟨B, hm, hB⟩ := model_at D he
  rw [hB hγ, hB hγ', B.matrixEqIntegral hγ hγ' e0_ne, hm]

theorem congr_own (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') (he : IsUniformLocal e)
    (h : γ =ᵐ[D.m] γ') : D.weightedFiltration γ e = D.weightedFiltration γ' e := by
  obtain ⟨B, hm, hB⟩ := model_at D he
  rw [hB hγ, hB hγ', B.monoIcoEq hγ hγ' (hm ▸ h) e0_ne]

theorem const_own (he : IsUniformLocal e) (ϱ : ℝ≥0) :
    D.weightedFiltration (fun _ => ϱ) e = ϱ • entropyFiltration W e := by
  rw [← D.one e he, ← smul_own D one_bdd he]
  exact congrArg (D.weightedFiltration · e) (funext fun _ => (mul_one ϱ).symm)

theorem zero_own (he : IsUniformLocal e) : D.weightedFiltration 0 e = 0 :=
  (const_own D he 0).trans (RadialMetricAction.valueEqZero_3 _)

theorem mass_own (hγ : IsBoundedWeight p γ) (he : IsUniformLocal e) :
    conePairing (entropyFiltration W e) (D.weightedFiltration γ e) = ∫ μ, (γ μ : ℝ) ∂D.m := by
  rw [← D.one e he, pairing_own D one_bdd hγ he]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  show ((1 : ℝ≥0) : ℝ) * (γ μ : ℝ) = γ μ
  rw [NNReal.coe_one, one_mul]

end OwnAbc.S07G1.ModelOwn

section Audit
open OwnAbc.S07G1.ModelOwn
#g1_direct move_F model_at smul_own add_own pairing_own congr_own zero_own mass_own
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; model_at smul_own add_own pairing_own zero_own mass_own ArithmeticProofFramework.ResidueGeometry.PrimeDigitModel.add
end Audit
