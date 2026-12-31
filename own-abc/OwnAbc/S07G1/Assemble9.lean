import OwnAbc.S07G1.Assemble8
import OwnAbc.S07G1.UnifOwn

/-! # Gaussian groundwork G7: Pythagoras with the leaves proved from scratch (measurement) -/

set_option autoImplicit false

noncomputable section
namespace OwnAbc.S07G1.Assemble9
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open OwnAbc.S07R5Pyth.Pyth OwnAbc.S07G1.Pair OwnAbc.S07G1.Const OwnAbc.S07G1.Digit OwnAbc.S07G1.Weight
open OwnAbc.S07G1.Orth OwnAbc.S07G1.Lift OwnAbc.S07G1.Flats OwnAbc.S07G1.Opp OwnAbc.S07G1.Meas OwnAbc.S07G1.MeasOwn
open OwnAbc.S07G1.AvgOwn OwnAbc.S07G1.Assemble8

theorem sl_g7 : OwnAbc.S07G1.OppOwn.SL :=
  open OwnAbc.S07G1.SplitOwn in
  { dl := OwnAbc.S07G1.SmallOwn.disjLocSet_own, ml := OwnAbc.S07G1.SmallOwn.moveLocSet_own,
    pu := OwnAbc.S07G1.UnifOwn.pairUniform_own, du := OwnAbc.S07G1.UnifOwn.digitsUnif_own,
    de := OwnAbc.S07G1.SmallOwn.digitExt_own,
    fi := fixInt_imp, ic := intCongr_imp, fc := fixCongr_imp, im := intMono_imp, te := topEq_imp, fo := fixOn_imp,
    oc := OwnAbc.S07G1.SmallOwn.onCoord_own, on := OwnAbc.S07G1.SmallOwn.onNeg_own
    fu := OwnAbc.S07G1.CylOwn.freshUniform_own
    hg := OwnAbc.S07G1.HomogOwn.homog_own
    hi := OwnAbc.S07G1.HomogOwn.homogIs_own
    di := OwnAbc.S07G1.LeafOwn.disjIndep_own
    id := OwnAbc.S07G1.LeafOwn.isDep_own
    lp := OwnAbc.S07G1.LeafOwn.locPair_own
    uk := OwnAbc.S07G1.LeafOwn.unionKer_own }

theorem oppositeFrom_g7 : OwnAbc.S07G1.Opp.OppositeFrom :=
  OwnAbc.S07G1.OppOwn.oppositeFrom_of OwnAbc.S07G1.OppOwn.ol_imp sl_g7

theorem digitOpposite_g7 : DigitOpposite :=
  digitOpposite_of leaves_g4 profCS_imp liftPath_imp boxCancel_imp coordOn_imp negStep_imp liftZero_imp
    entropyIndep_g4 entropyConst_of oppositeFrom_g7

theorem pyth_imported11 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
    {η l : ℝ} {j : ℕ} {G : PrimePowerFiltrationRule W j} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
    {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) :
    G E ⊞₂ offWindowDigitFiltration D η l j E = entropyFiltration W E ∧
      conePairing (G E) (offWindowDigitFiltration D η l j E) = 0 :=
  injectiveNotMemRange_of_deep digitFlat_g4 flatInsert_imp flatShift_imp modelAdd_imp modelPairing_imp digitOrth_g4
    entropyIndep_g4 entropyConst_of digitBlockIndep_imp
    digitsDetermine_imp entropyFlat_g4 smulBox_imp smulZero_imp
    digitUniform_imp digitOpposite_g7 pairingLipschitz_imp entropyAdditive_g4 boxNorm_imp asymptoticRadius_imp
    digitMeasureLog_g4' windowIntegral_imp h hG hE

end OwnAbc.S07G1.Assemble9

section Audit
open OwnAbc.S07G1.Assemble9
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; sl_g7 OwnAbc.S07G1.OppOwn.sl_imp oppositeFrom_g7 OwnAbc.S07G1.OppOwn.oppositeFrom_g6 pyth_imported11 OwnAbc.S07G1.Assemble8.pyth_imported10
end Audit
