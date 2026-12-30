import OwnAbc.S07G1.Lift
import OwnAbc.S07G1.Assemble2

/-! # Gaussian groundwork G2: digit orthogonality with (CancelSteps) ours too (measurement) -/

set_option autoImplicit false

noncomputable section
namespace OwnAbc.S07G1.Assemble3
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open OwnAbc.S07R5Pyth.Pyth OwnAbc.S07G1.Pair OwnAbc.S07G1.Const OwnAbc.S07G1.Digit OwnAbc.S07G1.Weight
open OwnAbc.S07G1.Lift

theorem cancelSteps_g2 : CancelSteps :=
  cancelSteps_of leaves_imp profCS_imp liftPath_imp boxCancel_imp coordOn_imp negStep_imp liftZero_imp cancelFrom_imp

theorem digitOrth_g2 : DigitOrth :=
  digitOrth_of leaves_imp pairIndep_imp
    (weightPolar_of' leaves_imp transport_imp coneAck_imp fixF_imp fixH_imp polarH_imp negStep_imp liftZero_imp
      cancelSteps_g2 succOrth_imp)
    weightFixed_imp digitUniform_imp

end OwnAbc.S07G1.Assemble3

open Lean Elab Command in
elab "#g1_has " r:ident " ; " cs:ident* : command => do
  let env ← getEnv
  for c in cs do
    let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo c)
    logInfo m!"{n} contains {r.getId}: {(OwnAbc.S07G1.repoThms env n).contains r.getId}"

section Audit
open OwnAbc.S07G1.Assemble3 OwnAbc.S07G1.Assemble2 OwnAbc.S07R5Pyth.Pyth
#g1_has ArithmeticProofFramework.HasGaussianChainLaw.algebraMapMapRingHom ; digitOrth_g2 cancelSteps_g2
  OwnAbc.S07G1.Lift.cancelFrom_imp
#g1_table ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ; digitOrth_g2 digitOrth_g1 digitOrth_imp
  cancelSteps_g2 OwnAbc.S07G1.Weight.cancelSteps_imp
end Audit

namespace OwnAbc.S07G1.Assemble3
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open OwnAbc.S07R5Pyth.Pyth OwnAbc.S07G1.Pair OwnAbc.S07G1.Const
theorem pyth_imported5 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
    {η l : ℝ} {j : ℕ} {G : PrimePowerFiltrationRule W j} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
    {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) :
    G E ⊞₂ offWindowDigitFiltration D η l j E = entropyFiltration W E ∧
      conePairing (G E) (offWindowDigitFiltration D η l j E) = 0 :=
  injectiveNotMemRange_of_deep digitFlat_imp flatInsert_imp flatShift_imp modelAdd_imp modelPairing_imp digitOrth_g2
    (entropyIndep_of indepRenaming_imp moveLoc_imp moveF_imp smulBox_imp) entropyConst_of digitBlockIndep_imp
    digitsDetermine_imp entropyFlat_imp smulBox_imp smulZero_imp
    digitUniform_imp digitOpposite_imp pairingLipschitz_imp entropyAdditive_imp boxNorm_imp asymptoticRadius_imp
    digitMeasureLog_imp windowIntegral_imp h hG hE
end OwnAbc.S07G1.Assemble3

section Audit2
open OwnAbc.S07G1.Assemble3 OwnAbc.S07R5Pyth.Pyth
#g1_peel pyth_imported5 ; ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ;
  digitOrth_g2 entropyFlat_imp digitFlat_imp digitOpposite_imp digitMeasureLog_imp modelAdd_imp modelPairing_imp
  entropyAdditive_imp
#g1_peel entropyFlat_imp ; ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ;
  ArithmeticProofFramework.HasGaussianChainLaw.algebraMapMapRingHom ArithmeticProofFramework.ResidueGeometry.matrixEqZero_6
  ArithmeticProofFramework.ResidueGeometry.matrixCondition_32 ArithmeticProofFramework.ResidueGeometry.matrixEqZero_8
#g1_peel digitOpposite_imp ; ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ;
  ArithmeticProofFramework.HasGaussianChainLaw.algebraMapMapRingHom ArithmeticProofFramework.ResidueGeometry.matrixEqZero_6
  ArithmeticProofFramework.ResidueGeometry.matrixCondition_32 ArithmeticProofFramework.ResidueGeometry.PrimeDigitModel.eqvRefl
#g1_peel digitFlat_imp ; ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ;
  ArithmeticProofFramework.HasGaussianChainLaw.algebraMapMapRingHom ArithmeticProofFramework.ResidueGeometry.matrixEqZero_6
  ArithmeticProofFramework.ResidueGeometry.PrimeDigitModel.eqvRefl
#g1_peel digitMeasureLog_imp ; ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ;
  ArithmeticProofFramework.HasGaussianChainLaw.algebraMapMapRingHom ArithmeticProofFramework.ResidueGeometry.matrixEqZero_6
  ArithmeticProofFramework.ResidueGeometry.PrimeDigitModel.eqvRefl
end Audit2
