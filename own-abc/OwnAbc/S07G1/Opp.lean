import OwnAbc.S07G1.OppCopy
import OwnAbc.S07G1.Flats

/-!
# Gaussian groundwork G3a: the opposite pair of the truncated entropy sum through our chain

Release `matrixSpanRange` (IsGoodRule.lean) builds, for uniform `E : Ω → Z/p^j`, an opposite `Ξ'` of the truncated
entropy sum against which every digit filtration cancels step by step. Its Gaussian inputs are eight facts: pairing of
disjoint paths (`matrixEqZero_14`), cancellation at lifts (`valuationBound_40`), centred coordinate chain
(`normIdentity`), the coordinate opposite pair (`valuationBound_30`), polarity of path filtrations (`matrixCondition_32`),
entropy of constants and of independent pairs (`valueEqZero_20`, `entropyFiltration_pair_and_orthogonal_of_indep`) and
orthogonality to invariants (`matrixEqZero_10`). All eight are ours from earlier rounds; the construction (box sums of
opposite pairs over the digit blocks) is the leaf `OppositeFrom`, stated with those facts as instance hypotheses.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace OwnAbc.S07G1.Opp
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open ArithmeticProofFramework.ResidueGeometry.G1Copy ArithmeticProofFramework.ResidueGeometry.G3Copy
open OwnAbc.S07R5Pyth.Pyth OwnAbc.S07G1.Gauss OwnAbc.S07G1.Pair OwnAbc.S07G1.Orth OwnAbc.S07G1.Weight
open OwnAbc.S07G1.Lift OwnAbc.S07G1.Flats
open scoped NNReal

/-- (OppositeFrom) **The truncated entropy sum has an opposite against which digit filtrations cancel** (release
`matrixSpanRange`, its Gaussian inputs as hypotheses). -/
def OppositeFrom : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense], OrthFacts W → OppFacts W →
    ∀ (D : PrimeDigitModel W) {j : ℕ} {E : MixedSampleSpace → ZMod (p ^ j)}, IsUniformLocal E →
    ∃ Ξ' : W.M.F, L2Filtration.IsOpposite (truncEntropySum W j E) Ξ' ∧
      ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, IsBoundedWeight p (γ i)) →
        L2Filtration.PairingsCancelOnSteps (truncEntropySum W j E) Ξ' (digitFiltration D j γ E)

/-- (AdditiveFrom) **The entropy pairing is additive on fixed filtrations** (release `matrixIdentity_74`, its Gaussian
inputs as hypotheses). -/
def AdditiveFrom : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense], OppFacts W → ∀ {Γ : Type} [Fintype Γ]
    {E : MixedSampleSpace → Γ}, IsUniformLocal E → ∀ {x y : W.M.F}, IsFixedByStabilizer E x → IsFixedByStabilizer E y →
    conePairing (entropyFiltration W E) (x ⊞₂ y) = conePairing (entropyFiltration W E) x + conePairing (entropyFiltration W E) y

/-! ## Ours -/

/-- The seven Gaussian facts of `OppFacts`, from our chain. -/
theorem oppFacts_of (L : Leaves) (CS : ProfCS) (LP : LiftPath) (BC : BoxCancel) (CO : CoordOn) (NS : NegStep)
    (LZ : LiftZero) (EI : EntropyIndep) (EC : EntropyConst) {p : ℕ} [Fact p.Prime] (W : ResidueGaussianGeometry p) :
    OppFacts W :=
  ⟨fun h h' hd => pairing_disjoint L.je L.ri L.bn L.ao L.pa W h h' hd,
    fun h h' hd => cancel_lift L CS LP BC CO NS LZ W h h' hd,
    fun I => (centred_radius L.je L.ri W (CO I)).1, opposite_coord NS LZ W, fun h => polar_F L h, EC,
    fun h => EI h⟩

/-- **(DigitOpposite), ours down to the construction leaf** (release `matrixSpanRange`). -/
theorem digitOpposite_of (L : Leaves) (CS : ProfCS) (LP : LiftPath) (BC : BoxCancel) (CO : CoordOn) (NS : NegStep)
    (LZ : LiftZero) (EI : EntropyIndep) (EC : EntropyConst) (OF : OppositeFrom) : DigitOpposite := by
  intro p _ W _ D j E hE
  exact OF (orthFacts_of L W) (oppFacts_of L CS LP BC CO NS LZ EI EC W) D hE

/-- **(EntropyAdditive), ours down to the additivity leaf** (release `matrixIdentity_74`). -/
theorem entropyAdditive_of (L : Leaves) (CS : ProfCS) (LP : LiftPath) (BC : BoxCancel) (CO : CoordOn) (NS : NegStep)
    (LZ : LiftZero) (EI : EntropyIndep) (EC : EntropyConst) (AF : AdditiveFrom) : EntropyAdditive := by
  intro p _ W _ Γ _ E hE x y hx hy
  exact AF (oppFacts_of L CS LP BC CO NS LZ EI EC W) hE hx hy

/-! ## Leaves discharged by the release copy (measurement only) -/
theorem additiveFrom_imp : AdditiveFrom := by
  intro p _ W _ f Γ _ E hE x y hx hy
  exact matrixIdentity74C OwnAbc.S07G1.Orth.partner_imp OwnAbc.S07G1.Orth.uniRange_imp hE hx hy

theorem oppositeFrom_imp : OppositeFrom := by
  intro p _ W _ o f D j E hE
  obtain ⟨B, hB⟩ := IndepIsDenseTheory.existsIndRangeIdentity hE
  exact ⟨_, (matrixSpanRangeC (D := D) hE hB).1, (matrixSpanRangeC (D := D) hE hB).2⟩

end OwnAbc.S07G1.Opp

section Audit
open OwnAbc.S07G1.Opp
#g1_direct oppFacts_of digitOpposite_of entropyAdditive_of
#g1_proof oppFacts_of digitOpposite_of entropyAdditive_of
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; oppositeFrom_imp additiveFrom_imp OwnAbc.S07R5Pyth.Pyth.entropyAdditive_imp
  OwnAbc.S07R5Pyth.Pyth.digitOpposite_imp
end Audit
