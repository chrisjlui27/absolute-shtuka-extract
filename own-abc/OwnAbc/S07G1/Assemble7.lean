import OwnAbc.S07G1.AvgOwn

/-! # Gaussian groundwork G4: Pythagoras with the averaging lemma and digit measure ours (measurement) -/

set_option autoImplicit false

noncomputable section
namespace OwnAbc.S07G1.Assemble7
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open OwnAbc.S07R5Pyth.Pyth OwnAbc.S07G1.Pair OwnAbc.S07G1.Const OwnAbc.S07G1.Digit OwnAbc.S07G1.Weight
open OwnAbc.S07G1.Orth OwnAbc.S07G1.Lift OwnAbc.S07G1.Flats OwnAbc.S07G1.Opp OwnAbc.S07G1.Meas OwnAbc.S07G1.MeasOwn
open OwnAbc.S07G1.AvgOwn

theorem avg_g4 : Avg := avg_of avgCopies_imp actInv_imp sumBound_imp stepBound_imp rootN_imp genZero_imp stepPair_imp fm0_imp

theorem leaves_g4 : Leaves := { leaves_imp with av := avg_g4, ort := ort_of avg_g4 integrate_imp fm0_imp }

theorem cancelSteps_g4 : CancelSteps :=
  cancelSteps_of leaves_g4 profCS_imp liftPath_imp boxCancel_imp coordOn_imp negStep_imp liftZero_imp cancelFrom_imp
theorem weightPolar_g4 : WeightPolar :=
  weightPolar_of' leaves_g4 transport_imp coneAck_imp fixF_imp fixH_imp polarH_imp negStep_imp liftZero_imp
    cancelSteps_g4 succOrth_imp
theorem digitOrth_g4 : DigitOrth := digitOrth_of leaves_g4 pairIndep_imp weightPolar_g4 weightFixed_imp digitUniform_imp
theorem entropyIndep_g4 : EntropyIndep := entropyIndep_of indepRenaming_imp moveLoc_imp moveF_imp smulBox_imp
theorem entropyFlat_g4 : EntropyFlat :=
  entropyFlat_of leaves_g4 flatOf_imp digitsUniform_imp uniformIndep_imp fixedEnt_imp digitUniform_imp
theorem digitFlat_g4 : DigitFlat := digitFlat_of leaves_g4 weightPolar_g4 modelFlat_imp digitsUniform_imp
theorem digitOpposite_g4 : DigitOpposite :=
  digitOpposite_of leaves_g4 profCS_imp liftPath_imp boxCancel_imp coordOn_imp negStep_imp liftZero_imp
    entropyIndep_g4 entropyConst_of oppositeFrom_imp
theorem entropyAdditive_g4 : EntropyAdditive :=
  entropyAdditive_of leaves_g4 profCS_imp liftPath_imp boxCancel_imp coordOn_imp negStep_imp liftZero_imp
    entropyIndep_g4 entropyConst_of additiveFrom_imp
theorem digitMeasureLog_g4' : DigitMeasureLog :=
  digitMeasureLog_of' leaves_g4 weightPolar_g4 profCS_imp liftPath_imp boxCancel_imp coordOn_imp negStep_imp
    liftZero_imp entropyIndep_g4 entropyConst_of profEnt_imp lowInt_imp entInt_imp pairSelf_imp smulRad_imp
    boxNorm_imp coordUniform_imp uniformEnt_imp modelSupport_imp oneBounded_imp indBounded_imp boundedComp_imp
    measT_imp coordOrth_imp embed_imp unique_imp

theorem pyth_imported9 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
    {η l : ℝ} {j : ℕ} {G : PrimePowerFiltrationRule W j} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
    {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) :
    G E ⊞₂ offWindowDigitFiltration D η l j E = entropyFiltration W E ∧
      conePairing (G E) (offWindowDigitFiltration D η l j E) = 0 :=
  injectiveNotMemRange_of_deep digitFlat_g4 flatInsert_imp flatShift_imp modelAdd_imp modelPairing_imp digitOrth_g4
    entropyIndep_g4 entropyConst_of digitBlockIndep_imp
    digitsDetermine_imp entropyFlat_g4 smulBox_imp smulZero_imp
    digitUniform_imp digitOpposite_g4 pairingLipschitz_imp entropyAdditive_g4 boxNorm_imp asymptoticRadius_imp
    digitMeasureLog_g4' windowIntegral_imp h hG hE

end OwnAbc.S07G1.Assemble7

section Audit
open OwnAbc.S07G1.Assemble7
#g1_has ArithmeticProofFramework.HasGaussianChainLaw.algebraMapMapRingHom ; pyth_imported9
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; digitOrth_g4 pyth_imported9
  OwnAbc.S07G1.Assemble6.pyth_imported8
#g1_peel pyth_imported9 ; ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ;
  digitOrth_g4 entropyFlat_g4 digitFlat_g4 digitOpposite_g4 digitMeasureLog_g4' entropyAdditive_g4
open OwnAbc.S07G1.Orth OwnAbc.S07G1.Weight OwnAbc.S07G1.Digit OwnAbc.S07G1.Lift OwnAbc.S07G1.Gauss OwnAbc.S07G1.Pair OwnAbc.S07R5Pyth.Pyth OwnAbc.S07G1.AvgOwn OwnAbc.S07G1.MeasOwn OwnAbc.S07G1.Flats OwnAbc.S07G1.Opp OwnAbc.S07G1.Meas in
#g1_peel pyth_imported9 ; ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ;
  embed_imp oppositeFrom_imp modelFlat_imp flatOf_imp cancelFrom_imp additiveFrom_imp lowInt_imp entInt_imp
  rootN_imp avgCopies_imp indepRenaming_imp transport_imp fixF_imp fixH_imp polarH_imp fixExt_imp ext_imp
  natAbs_imp spread_imp profAdd_imp liftPath_imp uniformEnt_imp coordUniform_imp profEnt_imp
end Audit
