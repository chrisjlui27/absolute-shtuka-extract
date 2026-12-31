import OwnAbc.S07G1.MeasCopy
import OwnAbc.S07G1.Opp
import OwnAbc.S07G1.FiltOwn

/-!
# Gaussian groundwork G3b: the digit measure is the log measure, through our chain

Release `PrimeDigitModel.measureIdentity_2` (`D.m = logMeasure p` for `p ≥ 3`: Weyl equidistribution plus the
self-similarity `m ∘ (·√2) = m`, read off two embeddings of the model). Its Gaussian inputs are: the zero path has
filtration 0 (`valueEqZero_25`), the radius of an entropy filtration is the entropy
(`radius_sq_entropyFiltration_eq_entropy`, through `normIdentity`), cancellation at lifts and the coordinate opposite
pair (`valuationBound_40`, `_30`, inside `submoduleConditionIdentity_2`), and the flat construction (`PrimeDigitModel.flat`).
All are ours; the measure argument itself is the leaf `MeasureFrom`, stated with those facts as instance hypotheses.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace OwnAbc.S07G1.Meas
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction MeasureTheory
open ArithmeticProofFramework.ResidueGeometry.G1Copy ArithmeticProofFramework.ResidueGeometry.G3Copy
open ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.G3Meas
open OwnAbc.S07R5Pyth.Pyth OwnAbc.S07G1.Gauss OwnAbc.S07G1.Const OwnAbc.S07G1.Orth OwnAbc.S07G1.Weight
open OwnAbc.S07G1.Lift OwnAbc.S07G1.Flats OwnAbc.S07G1.Opp OwnAbc.S07G1.Digit
open scoped NNReal

/-- (MeasureFrom) **The digit measure is the log measure** (release `PrimeDigitModel.measureIdentity_2`, its Gaussian
inputs as hypotheses). -/
def MeasureFrom : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense], OrthFacts W → DigitFacts W → OppFacts W →
    MeasFacts W → ∀ D : PrimeDigitModel W, 3 ≤ p → D.m = logMeasure p

/-- (ProfEnt) **The entropy profile of `ker Z` on a support of `Z` is the entropy of `Z`** (release
`valuationBoundIdentity_5`, `partitionEntropy_ker_eq_entropy`; no Gaussian content). -/
def ProfEnt : Prop :=
  ∀ {Γ : Type} {Z : MixedSampleSpace → Γ}, Loc Z → ∃ I : Finset MixedAlphabetIndex,
    (PartitionPath.F (Setoid.ker Z)).IsFiltrationOn I ∧
      PartitionPath.entropyProfilePairing I (PartitionPath.F (Setoid.ker Z)) (PartitionPath.F (Setoid.ker Z)) = H Z

/-! ## Ours -/

/-- **The radius of an entropy filtration is the entropy** (ours; release `radius_sq_entropyFiltration_eq_entropy`). -/
theorem radius_entropy (L : Leaves) (PE : ProfEnt) {p : ℕ} [Fact p.Prime] (W : ResidueGaussianGeometry p) {Γ : Type}
    {Z : MixedSampleSpace → Γ} (h : Loc Z) : radius (entropyFiltration W Z) ^ 2 = H Z := by
  obtain ⟨I, on, e⟩ := PE h
  show radius (W.F (PartitionPath.F (Setoid.ker Z))) ^ 2 = H Z
  rw [(centred_radius L.je L.ri W on).2, e]

/-- The two facts of `MeasFacts`, from our chain. -/
theorem measFacts_of (L : Leaves) (PE : ProfEnt) {p : ℕ} [Fact p.Prime] (W : ResidueGaussianGeometry p) :
    MeasFacts W :=
  ⟨F_zero W, fun h => radius_entropy L PE W h⟩

/-- **(DigitMeasureLog), ours down to the measure leaf** (release `PrimeDigitModel.measureIdentity_2`). -/
theorem digitMeasureLog_of (L : Leaves) (WP : WeightPolar) (CS : ProfCS) (LP : LiftPath) (BC : BoxCancel)
    (CO : CoordOn) (NS : NegStep) (LZ : LiftZero) (EI : EntropyIndep) (EC : EntropyConst) (PE : ProfEnt)
    (MF : MeasureFrom) : DigitMeasureLog := by
  intro p _ W _ D hp
  exact MF (orthFacts_of L W) (digitFacts_of WP W) (oppFacts_of L CS LP BC CO NS LZ EI EC W) (measFacts_of L PE W) D hp

/-! ## Leaves discharged by the release (measurement only) -/
theorem measureFrom_imp : MeasureFrom := by
  intro p _ W _ o d f m D hp
  exact measureIdentity2C D hp

theorem profEnt_imp : ProfEnt := by
  intro Γ Z h
  obtain ⟨I, hI⟩ := h.existsElimInrSubring
  exact ⟨I, OwnAbc.S07G1.FiltOwn.F_on hI, by
    rw [(PartitionPath.valuationBoundIdentity_5 hI le_rfl).2, partitionEntropy_ker_eq_entropy hI]⟩

end OwnAbc.S07G1.Meas

section Audit
open OwnAbc.S07G1.Meas
#g1_direct radius_entropy measFacts_of digitMeasureLog_of
#g1_proof radius_entropy measFacts_of digitMeasureLog_of
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; measureFrom_imp profEnt_imp
  OwnAbc.S07R5Pyth.Pyth.digitMeasureLog_imp
end Audit
