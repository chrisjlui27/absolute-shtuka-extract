import P.ResidueGeometry.ResidueBoundAssembly.Arithmetic
import P.AbcPolynomialMethod.TowerConstants.ArithmeticCondition
import OwnAbc.Audit

/-!
# Step 7, part A: per-leaf audits of the imported inputs of `LiftFamily.lean`

Nothing here is ours. The four dense-geometry inputs are rebuilt exactly as in the release's `arithmeticInProof_60`
(they are named here only so that they can be audited). The other leaves are release theorems, audited by name.
-/

set_option autoImplicit false

noncomputable section
namespace OwnAbc.S07LiftsLeaves

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry
open Arithmetic.E.WidthExponentTheory

section Imported
open Arithmetic.E.DenseGeometryEstimates

/-! The four dense-geometry inputs of (d), built exactly as in the release's `arithmeticInProof_60`
(each is itself a release assembly of named conditions). -/

theorem dense_num : SubringSubmoduleCondition := hbaseOrder

theorem dense_zero : SubringArithmeticCondition := by
  have nameInProof_2 : PrimeNeZeroCondition_6 := spanIdentityNotMemErase
  have uXYInProof : SubmoduleIndepCondition_2 := dependsOnInProof_7
  have rpowNonneg_2 : SubringBMembershipCondition := orderPowBound
  have meanInProof_5 : PrimeNeZeroCondition_9 := boxBox (hunifAckMembership nameInProof_2 hcInjective hGStep) topIdentity_10
  have stepsInProof : SubringArithmeticCondition_5 := arithmeticLeRfl neZeroSupportMonomial hbaseOrder rpowNonneg_2 meanInProof_5
  have hRootInProof_6 : SubringArithmeticCondition_6 := arithmeticLeRfl_2 hbaseOrder rpowNonneg_2 namesSubmoduleSize stepsInProof
  have nameInProof : SubringArithmeticCondition_4 := arithmeticLeRfl_3 hbaseOrder rpowNonneg_2 uXYInProof (locHat uXYInProof)
  exact @powZeroOneMul hbaseOrder rpowNonneg_2 hRootInProof_6 (insertNameValuePos nameInProof_2) zModLoc nameInProof
    zModLoc_3 zModLoc_2 submoduleZMod_54

theorem dense_succ : SubringArithmeticCondition_3 := by
  have uXYInProof : SubmoduleIndepCondition_2 := dependsOnInProof_7
  have rpowNonneg_2 : SubringBMembershipCondition := orderPowBound
  have preInProof_5 : PrimeNeZeroCondition_8 := preHx hxShiftZMod
  have nameInProof : SubringArithmeticCondition_4 := arithmeticLeRfl_3 hbaseOrder rpowNonneg_2 uXYInProof (locHat uXYInProof)
  have schemeCondition_5 : PrimeNeZeroCondition_10 :=
    succPre toNNRealToNNRealCoe preInProof_5 (casesZero_2 hxShiftZMod preInProof_5) hEInd
  exact @lamBound_25 hbaseOrder rpowNonneg_2 (accAdm hbaseOrder rpowNonneg_2 uXYInProof submoduleLam) nameInProof
    hyZMod hyZMod_2 hGStep_2 schemeCondition_5 zModAbel (valuationIdentitySize uXYInProof) zModLoc zModLoc_2 locLoc_2

theorem dense_small : SubringArithmeticCondition_2 := admRound hbaseOrder orderPowBound tEqSupport

end Imported

end OwnAbc.S07LiftsLeaves

#audit_ours OwnAbc.S07LiftsLeaves.dense_num
#audit_ours OwnAbc.S07LiftsLeaves.dense_zero
#audit_ours OwnAbc.S07LiftsLeaves.dense_succ
#audit_ours OwnAbc.S07LiftsLeaves.dense_small
#audit_ours Arithmetic.E.WidthExponentTheory.numSucc
#audit_ours Arithmetic.E.WidthExponentTheory.distInProof_4
#audit_ours Arithmetic.E.WidthExponentTheory.logBoundUnfold
#audit_ours Arithmetic.E.WidthExponentTheory.algebraicClosureZMod_3
#audit_ours Arithmetic.E.WidthExponentTheory.evalIdentity_9
#audit_ours Arithmetic.E.WidthExponentTheory.submoduleHj
#audit_ours Arithmetic.E.WidthExponentTheory.unfoldCons
#audit_ours Arithmetic.E.WidthExponentTheory.htposFactorialBound
#audit_ours Arithmetic.E.WidthExponentTheory.submoduleEvalIff
#audit_ours Arithmetic.E.WidthExponentTheory.logBoundLtOfLtOfLe
#audit_ours Arithmetic.E.WidthExponentTheory.arithmeticLeRfl_5
#audit_ours Arithmetic.E.WidthExponentTheory.arithmeticLeRfl_4
#audit_ours Arithmetic.E.WidthExponentTheory.haveILeRfl
#audit_ours Arithmetic.E.WidthExponentTheory.logBoundRed
#audit_ours Arithmetic.E.WidthExponentTheory.logBoundPlaceForm
#audit_ours Arithmetic.E.WidthExponentTheory.fibreWide
#audit_ours Arithmetic.E.WidthExponentTheory.sizesResPrimes
#audit_ours Arithmetic.ScaleRegime.arithmeticInProof_30
#audit_ours Arithmetic.E.LeFloorIffPrimesTheory.primesRes
#audit_ours Arithmetic.E.LeFloorIffPrimesTheory.PairMemDomUpperData.castNonnegLog
-- release comparison
#audit_ours Arithmetic.E.WidthExponentTheory.leastSymDistinct
#audit_ours Arithmetic.E.WidthExponentTheory.topSizes
#audit_ours Arithmetic.E.WidthExponentTheory.arithmeticInProof_60
#audit_ours Arithmetic.AbcPolynomialMethod.arithmeticCondition_10
