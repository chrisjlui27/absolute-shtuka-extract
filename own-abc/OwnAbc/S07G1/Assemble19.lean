import OwnAbc.S07G1.Assemble18
import OwnAbc.S07G1.NatCopy

/-! # Gaussian groundwork G12: Pythagoras with centred step indicators ours (measurement) -/

set_option autoImplicit false

noncomputable section
namespace OwnAbc.S07G1.Assemble19
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open OwnAbc.S07R5Pyth.Pyth OwnAbc.S07G1.Pair OwnAbc.S07G1.Const OwnAbc.S07G1.Digit OwnAbc.S07G1.Weight
open OwnAbc.S07G1.Orth OwnAbc.S07G1.Lift OwnAbc.S07G1.Flats OwnAbc.S07G1.Opp OwnAbc.S07G1.Meas OwnAbc.S07G1.MeasOwn
open OwnAbc.S07G1.AvgOwn
open OwnAbc.S07G1.ProbOwn OwnAbc.S07G1.SmallOwn

set_option linter.unusedVariables false in
theorem el_g11 : OwnAbc.S07G1.EmbOwn.EL where
  ucomp := @ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.comp
  uniq := @ArithmeticProofFramework.ResidueGeometry.uniqueApplySymmApply
  cone4 := @ArithmeticProofFramework.ResidueGeometry.coneIdentity_4
  span6 := @ArithmeticProofFramework.ResidueGeometry.IsDenseEqvTheory_2.spanIdentity_6
  coordGt := @ArithmeticProofFramework.ResidueGeometry.coordGt
  cardIndep := @ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep
  injPair := @ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.existsExistsInjectiveNatPair
  odInj := @ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.OrderDualCondition.injectiveAlgebraMap
  span2 := @ArithmeticProofFramework.ResidueGeometry.spanIdentity_2
  aeval72 := @ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.aevalIdentity_72
  conj := @ArithmeticProofFramework.ResidueGeometry.conj'
  valueNe3 := @ArithmeticProofFramework.ResidueGeometry.valueNeZero_3
  finsuppEqCoord := @ArithmeticProofFramework.ResidueGeometry.finsuppEqCoord
  subgroupEq := @OwnAbc.S07G1.SpanCopy.subgroupEquivEqAppC
  span40 := @OwnAbc.S07G1.SpanCopy.spanIdentity_40C
  bwConst := @ArithmeticProofFramework.ResidueGeometry.IsBoundedWeight.const
  xMem7 := @ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.xMembership_7
  rangeGt3 := @ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.rangeGt_3
  allGt2 := @ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.allGt_2
  zModId10 := @ArithmeticProofFramework.ResidueGeometry.zModIdentity_10
  finsuppLapply := @ArithmeticProofFramework.ResidueGeometry.finsuppLapplyIdentity
  memComap := @ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.memComapBoundGe
  cone5 := @ArithmeticProofFramework.ResidueGeometry.coneInProof_5
  cone4b := @ArithmeticProofFramework.ResidueGeometry.coneInProof_4
  tcTop := @ArithmeticProofFramework.L2Filtration.TopComapBoundConstData.topInProof
  tcComap := @ArithmeticProofFramework.L2Filtration.TopComapBoundConstData.comapBound
  allGt := @ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory.G3Meas.allGtC
  isoI := @ArithmeticProofFramework.GaussianGeometry.instIsIsometricSMulSubtypePermSampleSpaceMixedAlphabetIndexMemSubgroupRenamingGroupFM
  smulC := @ArithmeticProofFramework.ResidueGeometry.instSMulCommClassSubtypePermSampleSpaceMixedAlphabetIndexMemSubgroupMixedRenamingGroupNNRealFM
theorem embed_g11 : OwnAbc.S07G1.MeasOwn.Embed := OwnAbc.S07G1.EmbOwn.embed_of el_g11 OwnAbc.S07G1.EmbOwn.subl_imp

theorem avg_g4 : Avg := avg_of OwnAbc.S07G1.CopyOwn.avgCopies_own actInv_imp OwnAbc.S07G1.SubCopy.sumBound_own OwnAbc.S07G1.SubCopy.stepBound_own OwnAbc.S07G1.RootOwn.rootN_own OwnAbc.S07G1.SubCopy.genZero_own stepPair_imp fm0_imp

theorem leaves_g4 : Leaves where
  je := OwnAbc.S07G1.Gauss.jointExt_imp
  pi := OwnAbc.S07G1.Gauss.pairInt_imp
  mg := OwnAbc.S07G1.Gauss.marg_imp
  ri := OwnAbc.S07G1.Gauss.radInt_imp
  bn := boxNorm_imp
  ao := OwnAbc.S07G1.PPathOwn.addOn_own
  pa := OwnAbc.S07G1.AddOwn.profAdd_own
  sp := OwnAbc.S07G1.PPathOwn.spread_own
  rt := root_imp
  mv := OwnAbc.S07G1.Pair.moveF_imp
  ort := ort_of avg_g4 integrate_imp fm0_imp
  md := OwnAbc.S07G1.CopyOwn.moveDisj_own
  mf := mulFM_imp
  f0 := fm0_imp
  cl := clos_imp
  ex := ext_imp
  na := OwnAbc.S07G1.NatCopy.natAbs_own
  sl := stepLin_imp
  fa := fmAdd_imp
  av := avg_g4
  lt := lat_imp
  ac := act_imp
  ir := OwnAbc.S07G1.PathOwn.indepRenaming_own
  fo := fixOn_imp
  fe := fixExt_imp
  ur := OwnAbc.S07G1.RangeOwn.uniRange_own
  pt := OwnAbc.S07G1.RangeOwn.partner_own
  pg := OwnAbc.S07G1.RangeOwn.pairDisj_own

theorem cancelSteps_g4 : CancelSteps :=
  cancelSteps_of leaves_g4 OwnAbc.S07G1.ProfOwn.profCS_own OwnAbc.S07G1.ProfOwn.liftPath_own boxCancel_imp onCoord_own onNeg_own OwnAbc.S07G1.PathOwn.liftZero_own cancelFrom_imp
theorem weightPolar_g4 : WeightPolar :=
  weightPolar_of' leaves_g4 transport_imp coneAck_imp fixF_imp fixH_imp polarH_imp onNeg_own OwnAbc.S07G1.PathOwn.liftZero_own
    cancelSteps_g4 succOrth_imp
theorem digitOrth_g4 : DigitOrth := digitOrth_of leaves_g4 pairIndep_own weightPolar_g4 weightFixed_imp digitUniform_own
theorem entropyIndep_g4 : EntropyIndep := entropyIndep_of OwnAbc.S07G1.PathOwn.indepRenaming_own moveLoc_own moveF_imp smulBox_imp
theorem entropyFlat_g4 : EntropyFlat :=
  entropyFlat_of leaves_g4 flatOf_imp digitsUniform_own uniformIndep_own fixedEnt_imp digitUniform_own
theorem digitFlat_g4 : DigitFlat := digitFlat_of leaves_g4 weightPolar_g4 OwnAbc.S07G1.FlatOwn.modelFlat_own digitsUniform_own
theorem digitOpposite_g4 : DigitOpposite :=
  digitOpposite_of leaves_g4 OwnAbc.S07G1.ProfOwn.profCS_own OwnAbc.S07G1.ProfOwn.liftPath_own boxCancel_imp onCoord_own onNeg_own OwnAbc.S07G1.PathOwn.liftZero_own
    entropyIndep_g4 entropyConst_of OwnAbc.S07G1.Assemble9.oppositeFrom_g7
theorem entropyAdditive_g4 : EntropyAdditive :=
  entropyAdditive_of leaves_g4 OwnAbc.S07G1.ProfOwn.profCS_own OwnAbc.S07G1.ProfOwn.liftPath_own boxCancel_imp onCoord_own onNeg_own OwnAbc.S07G1.PathOwn.liftZero_own
    entropyIndep_g4 entropyConst_of OwnAbc.S07G1.RangeOwn.additiveFrom_g9
theorem digitMeasureLog_g4' : DigitMeasureLog :=
  digitMeasureLog_of' leaves_g4 weightPolar_g4 OwnAbc.S07G1.ProfOwn.profCS_own OwnAbc.S07G1.ProfOwn.liftPath_own boxCancel_imp onCoord_own onNeg_own
    OwnAbc.S07G1.PathOwn.liftZero_own entropyIndep_g4 entropyConst_of OwnAbc.S07G1.EntOwn.profEnt_own OwnAbc.S07G1.FlatOwn.lowInt_own OwnAbc.S07G1.FlatOwn.entInt_own pairSelf_imp smulRad_imp
    boxNorm_imp coordUniform_own uniformEnt_own modelSupport_imp oneBounded_imp indBounded_imp boundedComp_imp
    measT_imp coordOrth_imp embed_g11 OwnAbc.S07G1.WeylCopy.unique_own

theorem pyth_imported21 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
    {η l : ℝ} {j : ℕ} {G : PrimePowerFiltrationRule W j} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
    {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) :
    G E ⊞₂ offWindowDigitFiltration D η l j E = entropyFiltration W E ∧
      conePairing (G E) (offWindowDigitFiltration D η l j E) = 0 :=
  injectiveNotMemRange_of_deep digitFlat_g4 flatInsert_imp flatShift_imp OwnAbc.S07G1.FlatOwn.modelAdd_own OwnAbc.S07G1.FlatOwn.modelPairing_own digitOrth_g4
    entropyIndep_g4 entropyConst_of digitBlockIndep_own
    digitExt_own entropyFlat_g4 smulBox_imp smulZero_imp
    digitUniform_own digitOpposite_g4 pairingLipschitz_imp entropyAdditive_g4 boxNorm_imp asymptoticRadius_imp
    digitMeasureLog_g4' windowIntegral_imp h hG hE

end OwnAbc.S07G1.Assemble19

section Audit
open OwnAbc.S07G1.Assemble19
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; pyth_imported21 OwnAbc.S07G1.Assemble18.pyth_imported20
end Audit
