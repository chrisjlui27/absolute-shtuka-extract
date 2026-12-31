import OwnAbc.S07G1.FlatCopy

/-!
# Gaussian groundwork G2b: digit flats through our orthogonality chain (ours, modulo the flat construction)

Release `zModStrictBound` (entropy filtrations of the digits lie in one flat) and `PrimeDigitModel.flat` (so do all
weighted digit filtrations). Their Gaussian inputs are the orthogonality facts `matrixEqZero_8`, `matrixEqZero_10`
and the polarity `eqvRefl`; here they come from our `Orth.orth_block`, `Weight.pairing_invariant`,
`Weight.weightPolar_of'`. The flat construction itself (mutually independent, polar, fixed ⇒ one flat; the
weighted-model version) is a leaf, stated with the orthogonality facts as hypotheses (`OrthFacts`, `DigitFacts`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace OwnAbc.S07G1.Flats
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open ArithmeticProofFramework.ResidueGeometry.G1Copy
open OwnAbc.S07R5Pyth.Pyth OwnAbc.S07G1.Orth OwnAbc.S07G1.Weight OwnAbc.S07G1.Digit
open scoped NNReal

/-- (FlatOf) **Mutually independent, polar, fixed ⇒ one flat** (release `matrixConditionMembership`, orthogonality
inputs as hypotheses). -/
def FlatOf : Prop :=
  ∀ {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense], OrthFacts W → ∀ {σ : Type} [Fintype σ]
    {Γ : σ → Type} {Z : ∀ α, MixedSampleSpace → Γ α}, MutuallyIndependent Z → ∀ {x : σ → W.M.F},
    (∀ α, IsPolarToInvariants (x α) ∧ IsFixedByStabilizer (Z α) (x α)) →
      ∃ 𝒦 : Set W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ (∀ α, x α ∈ 𝒦) ∧ ∀ y ∈ 𝒦, IsPolarToInvariants y

/-- (ModelFlat) **The weighted filtrations of independent uniform variables lie in one flat** (release
`PrimeDigitModel.flat`, orthogonality and polarity inputs as hypotheses). -/
def ModelFlat : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense], OrthFacts W → DigitFacts W →
    ∀ (D : PrimeDigitModel W) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → ZMod p},
    (IsUniformLocal fun ω α => E α ω) →
      ∃ 𝒦 : Set W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ ∀ γ α, IsBoundedWeight p γ → D.weightedFiltration γ (E α) ∈ 𝒦

/-- (DigitsUniform) **The digit vector of a uniform `Z/p^j` variable is uniform** (release `zModGt`). -/
def DigitsUniform : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {j : ℕ} {E : MixedSampleSpace → ZMod (p ^ j)}, IsUniformLocal E →
    IsUniformLocal fun ω (i : Fin j) => (digitAt p i ∘ E) ω

/-- (UniformIndep) **Jointly uniform ⇒ mutually independent** (release `iffCardSubmoduleIndep`). -/
def UniformIndep : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)] {E : ∀ α, MixedSampleSpace → Γ α},
    (IsUniformLocal fun ω α => E α ω) → MutuallyIndependent E

/-- (FixedEnt) **An entropy filtration is fixed by the stabiliser of its variable** (release `submoduleMatrix_3`). -/
def FixedEnt : Prop :=
  ∀ {K : Type} [Field K] {W : GaussianGeometry K} {Γ : Type} {Z : MixedSampleSpace → Γ}, Loc Z →
    IsFixedByStabilizer Z (entropyFiltration W Z)

/-! ## Ours -/

/-- The orthogonality facts, from our chain. -/
theorem orthFacts_of (L : Leaves) {p : ℕ} [Fact p.Prime] (W : ResidueGaussianGeometry p) [W.IsDense] :
    OrthFacts W :=
  ⟨fun hN hx hy => orth_block L hN hx hy, fun hN hx hp => by rw [pairing_symm]; exact pairing_invariant L hN hx hp,
    L.ir, L.ur, L.pt, L.pg⟩

/-- The polarity of weighted digit filtrations, from our chain. -/
theorem digitFacts_of (WP : WeightPolar) {p : ℕ} [Fact p.Prime] (W : ResidueGaussianGeometry p) [W.IsDense] :
    DigitFacts W :=
  ⟨fun D γ hγ => ⟨D.eqv γ hγ, fun _ hE => WP D hγ hE⟩⟩

/-- **The digit entropy filtrations lie in one flat** (ours; release `zModStrictBound`). -/
theorem entropyFlat_of (L : Leaves) (FO : FlatOf) (DS : DigitsUniform) (UI : UniformIndep) (FE : FixedEnt)
    (DU : DigitUniform) : EntropyFlat := by
  intro p _ W _ j E hE
  obtain ⟨𝒦, flat, mem, -⟩ := FO (orthFacts_of L W) (UI (DS hE))
    (x := fun i : Fin j => entropyFiltration W (digitAt p i ∘ E))
    fun i => ⟨polar_entropy L (DU hE i.2).1, FE (DU hE i.2).1⟩
  exact ⟨𝒦, flat, fun i hi => mem ⟨i, hi⟩⟩

/-- **All weighted digit filtrations lie in one flat** (ours; release `PrimeDigitModel.flat` via `zModGt`). -/
theorem digitFlat_of (L : Leaves) (WP : WeightPolar) (MF : ModelFlat) (DS : DigitsUniform) : DigitFlat := by
  intro p _ W _ D j E hE
  obtain ⟨𝒦, flat, mem⟩ := MF (orthFacts_of L W) (digitFacts_of WP W) D (DS hE)
  exact ⟨𝒦, flat, fun γ hγ i hi => mem γ ⟨i, hi⟩ hγ⟩

/-! ## Leaves discharged by the release (measurement only) -/
theorem flatOf_imp : FlatOf := by
  intro K _ W _ o σ _ Γ Z h x hx
  exact G1Copy.matrixConditionMembership h hx
theorem modelFlat_imp : ModelFlat := by
  intro p _ W _ o d D σ _ _ E hE
  obtain ⟨𝒦, flat, mem, -⟩ := D.flatG1 hE
  exact ⟨𝒦, flat, mem⟩
theorem digitsUniform_imp : DigitsUniform := fun hE => IndepIsDenseTheory.zModGt hE
theorem uniformIndep_imp : UniformIndep := fun h => (iffCardSubmoduleIndep.1 h).2
theorem fixedEnt_imp : FixedEnt := fun h => submoduleMatrix_3 h

end OwnAbc.S07G1.Flats

section Audit
open OwnAbc.S07G1.Flats
#g1_direct orthFacts_of digitFacts_of entropyFlat_of digitFlat_of
#g1_proof orthFacts_of digitFacts_of entropyFlat_of digitFlat_of
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; flatOf_imp modelFlat_imp digitsUniform_imp
  uniformIndep_imp fixedEnt_imp OwnAbc.S07R5Pyth.Pyth.entropyFlat_imp OwnAbc.S07R5Pyth.Pyth.digitFlat_imp
end Audit
