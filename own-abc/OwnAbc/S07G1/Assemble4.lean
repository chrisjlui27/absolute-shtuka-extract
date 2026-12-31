import OwnAbc.S07G1.Flats
import OwnAbc.S07G1.Assemble3

/-! # Gaussian groundwork G2: Pythagoras with digit orthogonality and both digit flats through our chain (measurement) -/

set_option autoImplicit false

noncomputable section
namespace OwnAbc.S07G1.Assemble4
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open OwnAbc.S07R5Pyth.Pyth OwnAbc.S07G1.Pair OwnAbc.S07G1.Const OwnAbc.S07G1.Digit OwnAbc.S07G1.Weight
open OwnAbc.S07G1.Flats OwnAbc.S07G1.Assemble3

theorem weightPolar_g2 : WeightPolar :=
  weightPolar_of' leaves_imp transport_imp coneAck_imp fixF_imp fixH_imp polarH_imp negStep_imp liftZero_imp
    cancelSteps_g2 succOrth_imp

theorem entropyFlat_g2 : EntropyFlat :=
  entropyFlat_of leaves_imp flatOf_imp digitsUniform_imp uniformIndep_imp fixedEnt_imp digitUniform_imp

theorem digitFlat_g2 : DigitFlat := digitFlat_of leaves_imp weightPolar_g2 modelFlat_imp digitsUniform_imp

theorem pyth_imported6 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
    {η l : ℝ} {j : ℕ} {G : PrimePowerFiltrationRule W j} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
    {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) :
    G E ⊞₂ offWindowDigitFiltration D η l j E = entropyFiltration W E ∧
      conePairing (G E) (offWindowDigitFiltration D η l j E) = 0 :=
  injectiveNotMemRange_of_deep digitFlat_g2 flatInsert_imp flatShift_imp modelAdd_imp modelPairing_imp digitOrth_g2
    (entropyIndep_of indepRenaming_imp moveLoc_imp moveF_imp smulBox_imp) entropyConst_of digitBlockIndep_imp
    digitsDetermine_imp entropyFlat_g2 smulBox_imp smulZero_imp
    digitUniform_imp digitOpposite_imp pairingLipschitz_imp entropyAdditive_imp boxNorm_imp asymptoticRadius_imp
    digitMeasureLog_imp windowIntegral_imp h hG hE

end OwnAbc.S07G1.Assemble4

section Audit
open OwnAbc.S07G1.Assemble4 OwnAbc.S07G1.Assemble3 OwnAbc.S07R5Pyth.Pyth
#g1_has ArithmeticProofFramework.HasGaussianChainLaw.algebraMapMapRingHom ; entropyFlat_g2 digitFlat_g2 pyth_imported6
  digitOpposite_imp digitMeasureLog_imp
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; entropyFlat_g2 digitFlat_g2
#g1_peel pyth_imported6 ; ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ;
  digitOrth_g2 entropyFlat_g2 digitFlat_g2 digitOpposite_imp digitMeasureLog_imp
end Audit
