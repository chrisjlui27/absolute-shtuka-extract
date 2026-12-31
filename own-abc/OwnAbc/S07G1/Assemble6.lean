import OwnAbc.S07G1.MeasOwn
import OwnAbc.S07G1.Assemble5

/-! # Gaussian groundwork G4: Pythagoras with the digit-measure argument ours (measurement) -/

set_option autoImplicit false

noncomputable section
namespace OwnAbc.S07G1.Assemble6
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open OwnAbc.S07R5Pyth.Pyth OwnAbc.S07G1.Pair OwnAbc.S07G1.Const OwnAbc.S07G1.Digit OwnAbc.S07G1.Weight
open OwnAbc.S07G1.Orth OwnAbc.S07G1.Lift OwnAbc.S07G1.Flats OwnAbc.S07G1.Opp OwnAbc.S07G1.Meas OwnAbc.S07G1.MeasOwn
open OwnAbc.S07G1.Assemble3 OwnAbc.S07G1.Assemble4 OwnAbc.S07G1.Assemble5

theorem digitMeasureLog_g4 : DigitMeasureLog :=
  digitMeasureLog_of' leaves_imp weightPolar_g2 profCS_imp liftPath_imp boxCancel_imp coordOn_imp negStep_imp
    liftZero_imp entropyIndep_g3 entropyConst_of profEnt_imp lowInt_imp entInt_imp pairSelf_imp smulRad_imp
    boxNorm_imp coordUniform_imp uniformEnt_imp modelSupport_imp oneBounded_imp indBounded_imp boundedComp_imp
    measT_imp coordOrth_imp embed_imp unique_imp

theorem pyth_imported8 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
    {η l : ℝ} {j : ℕ} {G : PrimePowerFiltrationRule W j} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
    {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) :
    G E ⊞₂ offWindowDigitFiltration D η l j E = entropyFiltration W E ∧
      conePairing (G E) (offWindowDigitFiltration D η l j E) = 0 :=
  injectiveNotMemRange_of_deep digitFlat_g2 flatInsert_imp flatShift_imp modelAdd_imp modelPairing_imp digitOrth_g2
    entropyIndep_g3 entropyConst_of digitBlockIndep_imp
    digitsDetermine_imp entropyFlat_g2 smulBox_imp smulZero_imp
    digitUniform_imp digitOpposite_g3 pairingLipschitz_imp entropyAdditive_g3 boxNorm_imp asymptoticRadius_imp
    digitMeasureLog_g4 windowIntegral_imp h hG hE

end OwnAbc.S07G1.Assemble6

section Audit
open OwnAbc.S07G1.Assemble6 OwnAbc.S07G1.Assemble5 OwnAbc.S07G1.Assemble4 OwnAbc.S07G1.Assemble3
#g1_has ArithmeticProofFramework.HasGaussianChainLaw.algebraMapMapRingHom ; digitMeasureLog_g4 pyth_imported8
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; digitMeasureLog_g4 pyth_imported8
#g1_peel pyth_imported8 ; ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ;
  digitOrth_g2 entropyFlat_g2 digitFlat_g2 digitOpposite_g3 digitMeasureLog_g4 entropyAdditive_g3
open OwnAbc.S07G1.Orth OwnAbc.S07G1.Weight OwnAbc.S07G1.Digit OwnAbc.S07G1.Lift OwnAbc.S07G1.Gauss OwnAbc.S07G1.Pair OwnAbc.S07R5Pyth.Pyth in
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; avg_imp ort_imp spread_imp root_imp moveF_imp moveDisj_imp
  mulFM_imp fm0_imp clos_imp ext_imp natAbs_imp stepLin_imp fmAdd_imp lat_imp act_imp indepRenaming_imp fixOn_imp
  fixExt_imp jointExt_imp pairInt_imp marg_imp radInt_imp boxNorm_imp addOn_imp profAdd_imp pairIndep_imp
  weightFixed_imp digitUniform_imp transport_imp coneAck_imp fixF_imp fixH_imp polarH_imp negStep_imp liftZero_imp
  succOrth_imp cancelFrom_imp profCS_imp liftPath_imp boxCancel_imp coordOn_imp
open OwnAbc.S07G1.Orth OwnAbc.S07G1.Weight OwnAbc.S07G1.Digit OwnAbc.S07G1.Lift OwnAbc.S07G1.Gauss OwnAbc.S07G1.Pair OwnAbc.S07R5Pyth.Pyth in
#g1_peel digitOrth_g2 ; ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ;
  avg_imp cancelFrom_imp indepRenaming_imp pairIndep_imp weightFixed_imp transport_imp coneAck_imp fixF_imp fixH_imp polarH_imp
  lat_imp act_imp spread_imp fixOn_imp fixExt_imp ort_imp
end Audit
