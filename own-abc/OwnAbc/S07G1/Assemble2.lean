import OwnAbc.S07G1.Weight
import OwnAbc.S07G1.Assemble

/-! # Gaussian groundwork G1: the Pythagoras identity with all round-G1 layers plugged in (measurement) -/

set_option autoImplicit false

noncomputable section
namespace OwnAbc.S07G1.Assemble2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open OwnAbc.S07R5Pyth.Pyth OwnAbc.S07G1.Pair OwnAbc.S07G1.Const OwnAbc.S07G1.Digit OwnAbc.S07G1.Weight

/-- Digit orthogonality, ours down to the G1 leaves (all discharged by the release here). -/
theorem digitOrth_g1 : DigitOrth :=
  digitOrth_of leaves_imp pairIndep_imp
    (weightPolar_of' leaves_imp transport_imp coneAck_imp fixF_imp fixH_imp polarH_imp negStep_imp liftZero_imp cancelSteps_imp succOrth_imp)
    weightFixed_imp digitUniform_imp

theorem pyth_imported4 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
    {η l : ℝ} {j : ℕ} {G : PrimePowerFiltrationRule W j} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
    {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) :
    G E ⊞₂ offWindowDigitFiltration D η l j E = entropyFiltration W E ∧
      conePairing (G E) (offWindowDigitFiltration D η l j E) = 0 :=
  injectiveNotMemRange_of_deep digitFlat_imp flatInsert_imp flatShift_imp modelAdd_imp modelPairing_imp digitOrth_g1
    (entropyIndep_of indepRenaming_imp moveLoc_imp moveF_imp smulBox_imp) entropyConst_of digitBlockIndep_imp
    digitsDetermine_imp entropyFlat_imp smulBox_imp smulZero_imp
    digitUniform_imp digitOpposite_imp pairingLipschitz_imp entropyAdditive_imp boxNorm_imp asymptoticRadius_imp
    digitMeasureLog_imp windowIntegral_imp h hG hE

end OwnAbc.S07G1.Assemble2

section Audit
open OwnAbc.S07G1.Assemble2 OwnAbc.S07R5Pyth.Pyth OwnAbc.S07G1.Pair OwnAbc.S07G1.Digit OwnAbc.S07G1.Weight
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; digitOrth_g1 digitOrth_imp
#g1_peel digitOrth_g1 ; ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ;
  leaves_imp pairIndep_imp weightFixed_imp transport_imp coneAck_imp fixF_imp fixH_imp polarH_imp negStep_imp
  liftZero_imp cancelSteps_imp succOrth_imp cancelSteps_imp ArithmeticProofFramework.HasGaussianChainLaw.algebraMapMapRingHom
#g1_peel pyth_imported4 ; ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ;
  leaves_imp pairIndep_imp weightFixed_imp transport_imp coneAck_imp fixF_imp fixH_imp polarH_imp negStep_imp
  liftZero_imp cancelSteps_imp succOrth_imp entropyFlat_imp
  ArithmeticProofFramework.HasGaussianChainLaw.algebraMapMapRingHom
  modelAdd_imp modelPairing_imp digitFlat_imp digitOpposite_imp entropyAdditive_imp digitMeasureLog_imp
end Audit
