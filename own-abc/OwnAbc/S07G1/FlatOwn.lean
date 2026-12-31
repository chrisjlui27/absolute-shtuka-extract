import OwnAbc.S07G1.ModelOwn
import OwnAbc.S07G1.MeasOwn

/-!
# Gaussian groundwork G7j: the model flat and the two pairing integrals with our digit-model operations

Release-text flat construction (`flatG1` of `FlatCopy`) with the digit-model operations `add`, `smul`, `aevalIff`
replaced by `ModelOwn.add_own`, `smul_own`, `zero_own`, and the leaves `ModelFlat`, `LowInt`, `EntInt` discharged.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace OwnAbc.S07G1.FlatOwn
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 DupNamespaceIsDenseTheory
open ArithmeticProofFramework.ResidueGeometry.G1Copy ArithmeticProofFramework.ResidueGeometry.PrimeDigitModel
open OwnAbc.S07G1.ModelOwn
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p}
variable [W.IsDense] (D : PrimeDigitModel W) {γ γ' : ℝ → ℝ≥0} {e e' : MixedSampleSpace → ZMod p}
variable [G1Copy.OrthFacts W]
theorem constMeasureSmulEqG7 (he : IsUniformLocal e) : SmulBoxSpanDisjointUnionRightData {x | ∃ γ, IsBoundedWeight p γ ∧ x = D.weightedFiltration γ e} where
  zero := ⟨0, .const 0, (zero_own D he).symm⟩
  smul := by
    rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨_, hγ.smul c, (smul_own D hγ he c).symm⟩
  box := by
    rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨_, hγ.add hγ', (add_own D hγ hγ' he).symm⟩
theorem matrixIdentity_173G7 (he : IsUniformLocal e) {γ₀ γ γ'} (linkInProof_2 : IsBoundedWeight p γ₀) (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') :
    conePairing (D.weightedFiltration γ₀ e) (D.weightedFiltration (γ + γ') e) = conePairing (D.weightedFiltration γ₀ e) (D.weightedFiltration γ e) + conePairing (D.weightedFiltration γ₀ e) (D.weightedFiltration γ' e) := by
  obtain ⟨B, -, hB⟩ := model_at D he
  obtain ⟨𝒦, flat, mem, -⟩ := B.flatIdentity (fun _ : Unit => ArithmeticProofFramework.ResidueGeometry.e p 0) (fun _ => coordFunctional p 0)
    (fun _ => (finsuppSingleEqOfNe 0).cofiniteEqAtTopEventuallyCofinite fun h => by simpa [coordFunctional] using LinearMap.congr_fun h (Finsupp.single 0 1))
    fun _ _ => by simp [ArithmeticProofFramework.ResidueGeometry.e, coordFunctional]
  rw [add_own D hγ hγ' he, hB linkInProof_2, hB hγ, hB hγ']
  exact flat.add _ (mem _ () hγ).1 _ (mem _ () hγ').1 _ (mem _ () linkInProof_2).1

theorem flatG7 [DigitFacts W] {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → ZMod p} (hE : IsUniformLocal fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ (∀ γ α, IsBoundedWeight p γ → D.weightedFiltration γ (E α) ∈ 𝒦) ∧
      (∀ x ∈ 𝒦, IsPolarToInvariants x ∧ IsFixedByStabilizer (fun ω α => E α ω) x) ∧
      ∀ x ∈ 𝒦, ∃ γ : σ → ℝ → ℝ≥0, (∀ α, IsBoundedWeight p (γ α)) ∧ x = boxSum Finset.univ fun α => D.weightedFiltration (γ α) (E α) := by
  have valuationIdentity_2 : ∀ α, IsUniformLocal (E α) := fun α =>
    (OwnAbc.S07G1.UnifOwn.pairUniform_own.1 (OwnAbc.S07G1.UnifOwn.uniform_equiv hE (Equiv.piSplitAt α fun _ => ZMod p))).1
  have indep : MutuallyIndependent E := OwnAbc.S07G1.ProbOwn.uniformIndep_own hE
  obtain ⟨Z, -, hZImpl⟩ := G1Copy.OrthFacts.pt (W := W) Unit hE.1
  have prod := fun (γ γ' : σ → ℝ → ℝ≥0) (hγ : ∀ α, IsBoundedWeight p (γ α)) (hγ' : ∀ α, IsBoundedWeight p (γ' α)) =>
    G1Copy.matrixConditionEqDist indep hZImpl.symm (fun α => constMeasureSmulEqG7 D (valuationIdentity_2 α))
      (by rintro α _ ⟨γ, hγ, rfl⟩; exact ⟨(DigitFacts.ev D hγ).isCentered _ (valuationIdentity_2 α), (D.eqv γ hγ).aevalEqU (valuationIdentity_2 α)⟩)
      (fun α => ⟨γ α, hγ α, rfl⟩) (fun α => ⟨γ' α, hγ' α, rfl⟩) (submoduleMatrixIsClosed Z).1.zero (submoduleMatrixIsClosed Z).1.zero
  simp only [boxEqTop, matrixEqZero_2, add_zero] at prod
  have box : ∀ γ γ' : σ → ℝ → ℝ≥0, (∀ α, IsBoundedWeight p (γ α)) → (∀ α, IsBoundedWeight p (γ' α)) →
      (boxSum Finset.univ fun α => D.weightedFiltration (γ α) (E α)) ⊞₂ (boxSum Finset.univ fun α => D.weightedFiltration (γ' α) (E α)) =
        boxSum Finset.univ fun α => D.weightedFiltration (γ α + γ' α) (E α) := fun γ γ' hγ hγ' => by
    simp only [(prod γ γ' hγ hγ').2.2.2, add_own D (hγ _) (hγ' _) (valuationIdentity_2 _)]
  refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, fun γ α hγ => ?_, ?_, fun _ hx => hx⟩
  · exact ⟨0, fun _ => .const 0, (spanEqZero_3G1 fun α _ => zero_own D (valuationIdentity_2 α)).symm⟩
  · rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨_, fun α => (hγ α).smul c, by simp only [spanIdentity_3G1, smul_own D (hγ _) (valuationIdentity_2 _)]⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨_, fun α => (hγ α).add (hγ' α), box γ γ' hγ hγ'⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩ _ ⟨γ₀, linkInProof_2, rfl⟩
    rw [box γ γ' hγ hγ', (prod γ₀ _ linkInProof_2 fun α => (hγ α).add (hγ' α)).2.2.1, (prod γ₀ γ linkInProof_2 hγ).2.2.1,
      (prod γ₀ γ' linkInProof_2 hγ').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => matrixIdentity_173G7 D (valuationIdentity_2 α) (linkInProof_2 α) (hγ α) (hγ' α)
  · refine ⟨Pi.single α γ, fun β => ?_, ?_⟩
    · by_cases hβ : β = α
      · rwa [hβ, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hβ]
        exact .const 0
    · rw [spanIdentity_9G1 (α := α) fun β hβ => by rw [Pi.single_eq_of_ne hβ, zero_own D (valuationIdentity_2 β)], Pi.single_eq_same]
  · rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨(prod γ γ hγ hγ).1, (submoduleMatrixIsClosed _).1.spanInProof fun α _ =>
      ((D.eqv _ (hγ α)).aevalEqU (valuationIdentity_2 α)).mono fun _ _ h => congrFun h α⟩
end OwnAbc.S07G1.FlatOwn

namespace OwnAbc.S07G1.FlatOwn
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open OwnAbc.S07G1.Flats OwnAbc.S07G1.MeasOwn OwnAbc.S07G1.ModelOwn
theorem modelFlat_own : ModelFlat := by
  intro p _ W _ o d D σ _ _ E hE
  obtain ⟨𝒦, flat, mem, -⟩ := flatG7 D hE
  exact ⟨𝒦, flat, mem⟩
theorem modelAdd_own : OwnAbc.S07R5Pyth.Pyth.ModelAdd := by
  intro p _ W _ D γ γ' hγ hγ' e he
  exact add_own D hγ hγ' he
theorem modelPairing_own : OwnAbc.S07R5Pyth.Pyth.ModelPairing := by
  intro p _ W _ D γ γ' hγ hγ' e he
  exact pairing_own D hγ hγ' he
theorem lowInt_own : LowInt := by
  intro p _ W _ D e γ γ' he hγ hγ'
  exact pairing_own D hγ hγ' he
theorem entInt_own : EntInt := by
  intro p _ W _ D e γ he hγ
  exact mass_own D hγ he
end OwnAbc.S07G1.FlatOwn

section Audit
open OwnAbc.S07G1.FlatOwn
#g1_direct modelFlat_own lowInt_own entInt_own modelAdd_own modelPairing_own
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; modelFlat_own lowInt_own entInt_own OwnAbc.S07G1.Flats.modelFlat_imp OwnAbc.S07G1.MeasOwn.lowInt_imp
end Audit
