import OwnAbc.S07G1.Pair

/-! # Gaussian groundwork G1: the Pythagoras identity with the round-G1 layers plugged in (measurement) -/

set_option autoImplicit false

noncomputable section
namespace OwnAbc.S07G1.Assemble
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open OwnAbc.S07R5Pyth.Pyth OwnAbc.S07G1.Pair OwnAbc.S07G1.Const

/-- The release weight of `injectiveNotMemRange` through round 5's second layer, with (EntConst) and (EntIndep)
ours (their leaves discharged by the release). -/
theorem pyth_imported3 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
    {η l : ℝ} {j : ℕ} {G : PrimePowerFiltrationRule W j} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
    {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) :
    G E ⊞₂ offWindowDigitFiltration D η l j E = entropyFiltration W E ∧
      conePairing (G E) (offWindowDigitFiltration D η l j E) = 0 :=
  injectiveNotMemRange_of_deep digitFlat_imp flatInsert_imp flatShift_imp modelAdd_imp modelPairing_imp digitOrth_imp
    (entropyIndep_of indepRenaming_imp moveLoc_imp moveF_imp smulBox_imp) entropyConst_of digitBlockIndep_imp
    digitsDetermine_imp entropyFlat_imp smulBox_imp smulZero_imp
    digitUniform_imp digitOpposite_imp pairingLipschitz_imp entropyAdditive_imp boxNorm_imp asymptoticRadius_imp
    digitMeasureLog_imp windowIntegral_imp h hG hE

end OwnAbc.S07G1.Assemble

section Audit
open OwnAbc.S07G1.Assemble OwnAbc.S07R5Pyth.Pyth OwnAbc.S07G1.Pair
#g1_peel pyth_imported3 ; ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc ;
  indepRenaming_imp moveLoc_imp moveF_imp
  ArithmeticProofFramework.ResidueGeometry.matrixEqZero_8 ArithmeticProofFramework.ResidueGeometry.stepWord
  ArithmeticProofFramework.ResidueGeometry.matrixConditionMembership entropyFlat_imp
  ArithmeticProofFramework.ResidueGeometry.PrimeDigitModel.eqvRefl digitOrth_imp
  ArithmeticProofFramework.HasGaussianChainLaw.algebraMapMapRingHom
  modelAdd_imp modelPairing_imp digitFlat_imp digitOpposite_imp entropyAdditive_imp digitMeasureLog_imp
end Audit
