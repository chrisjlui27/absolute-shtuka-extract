import OwnAbc.S07G1.Meas
import OwnAbc.S07G1.Assemble4

/-! # Gaussian groundwork G3: Pythagoras with every Gaussian route through our chain (measurement) -/

set_option autoImplicit false

noncomputable section
namespace OwnAbc.S07G1.Assemble5
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open OwnAbc.S07R5Pyth.Pyth OwnAbc.S07G1.Pair OwnAbc.S07G1.Const OwnAbc.S07G1.Digit OwnAbc.S07G1.Weight
open OwnAbc.S07G1.Orth OwnAbc.S07G1.Lift OwnAbc.S07G1.Flats OwnAbc.S07G1.Opp OwnAbc.S07G1.Meas
open OwnAbc.S07G1.Assemble3 OwnAbc.S07G1.Assemble4

theorem entropyIndep_g3 : EntropyIndep := entropyIndep_of indepRenaming_imp moveLoc_imp moveF_imp smulBox_imp

theorem digitOpposite_g3 : DigitOpposite :=
  digitOpposite_of leaves_imp profCS_imp liftPath_imp boxCancel_imp coordOn_imp negStep_imp liftZero_imp
    entropyIndep_g3 entropyConst_of oppositeFrom_imp

theorem digitMeasureLog_g3 : DigitMeasureLog :=
  digitMeasureLog_of leaves_imp weightPolar_g2 profCS_imp liftPath_imp boxCancel_imp coordOn_imp negStep_imp
    liftZero_imp entropyIndep_g3 entropyConst_of profEnt_imp measureFrom_imp

theorem entropyAdditive_g3 : EntropyAdditive :=
  entropyAdditive_of leaves_imp profCS_imp liftPath_imp boxCancel_imp coordOn_imp negStep_imp liftZero_imp
    entropyIndep_g3 entropyConst_of additiveFrom_imp

theorem pyth_imported7 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
    {η l : ℝ} {j : ℕ} {G : PrimePowerFiltrationRule W j} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
    {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) :
    G E ⊞₂ offWindowDigitFiltration D η l j E = entropyFiltration W E ∧
      conePairing (G E) (offWindowDigitFiltration D η l j E) = 0 :=
  injectiveNotMemRange_of_deep digitFlat_g2 flatInsert_imp flatShift_imp modelAdd_imp modelPairing_imp digitOrth_g2
    entropyIndep_g3 entropyConst_of digitBlockIndep_imp
    digitsDetermine_imp entropyFlat_g2 smulBox_imp smulZero_imp
    digitUniform_imp digitOpposite_g3 pairingLipschitz_imp entropyAdditive_g3 boxNorm_imp asymptoticRadius_imp
    digitMeasureLog_g3 windowIntegral_imp h hG hE

end OwnAbc.S07G1.Assemble5

section Audit
open OwnAbc.S07G1.Assemble5 OwnAbc.S07G1.Assemble4 OwnAbc.S07G1.Assemble3
#g1_has ArithmeticProofFramework.HasGaussianChainLaw.algebraMapMapRingHom ; digitOpposite_g3 digitMeasureLog_g3
  entropyAdditive_g3 pyth_imported7
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; digitOpposite_g3 digitMeasureLog_g3
  pyth_imported7 OwnAbc.S07G1.Assemble4.pyth_imported6
#g1_peel pyth_imported7 ; ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ;
  digitOrth_g2 entropyFlat_g2 digitFlat_g2 digitOpposite_g3 digitMeasureLog_g3 entropyAdditive_g3
end Audit
