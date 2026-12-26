import P.SzpiroConjecture.LSeriesBounds.Corollaries
import P.SzpiroConjecture.LSeriesBounds.NeZeroDifferentiable
import P.SzpiroConjecture.LSeriesBounds.LiftCondition
import P.SzpiroConjecture.LSeriesBounds.MaxGamma
import P.SzpiroConjecture.LSeriesBounds.FactorialExp
import P.SzpiroConjecture.LSeriesBounds.AbsNonnegLeAbsSelf
import P.SzpiroConjecture.LSeriesBounds.MinLtMin
import P.SzpiroConjecture.LSeriesBounds.MaxFactorial
import P.SzpiroConjecture.LSeriesBounds.ModularGroupLIdentity
import P.SzpiroConjecture.LSeriesBounds.ChebyshevNonnegLog
import P.SzpiroConjecture.LSeriesBounds.HCoeff2
import P.SzpiroConjecture.LSeriesBounds.SumIdentity
import P.SzpiroConjecture.LSeriesBounds.HsizeHbound
import P.SzpiroConjecture.LSeriesBounds.HdiscHsize
import P.SzpiroConjecture.LSeriesBounds.HCoeffHCmax
import P.SzpiroConjecture.LSeriesBounds.LogMulPos2
import P.SzpiroConjecture.LSeriesBounds.HCoeffMax
import P.SzpiroConjecture.LSeriesBounds.HCoeffSubgroupEquiv
import P.SzpiroConjecture.LSeriesBounds.LogMulPos
import P.SzpiroConjecture.LSeriesBounds.WeierstrassCurveAffine
import P.SzpiroConjecture.LSeriesBounds.WeierstrassCurveMapC
import P.SzpiroConjecture.LSeriesBounds.HCoeff
import P.SzpiroConjecture.ModularParametrization.IcoIciOneBound
import P.SzpiroConjecture.MinimalDiscriminants.HComp2
import P.SzpiroConjecture.CanonicalHeightBounds.HaffineLogLogHdisc

section

namespace Corollaries

open AbcStatement

theorem icoIci_5 : CuspFormExpCondition_2 :=
  corollariesInProof_207 neZeroDifferentiable icoIci
    (ofComplexInProof_4 icoIci injOnOfComplex) injOnOfComplex icoIciErrImp
    liftCondition_96 maxGamma factorialExp

theorem icoIci_4 : CuspFormIteratedDerivCondition_2 :=
  corollariesInProof_244 neZeroDifferentiable icoIci
    (ofComplexInProof_4 icoIci injOnOfComplex) injOnOfComplex icoIciErrImp
    liftCondition_96 maxGamma factorialExp absNonnegLeAbsSelf
    maxEqZeroOrPos minLtMin_5 maxFactorial_5

theorem corollariesHsizeHbound : WeierstrassCurveIsGloballyMinimal_11 :=
  corollariesInProof_187 cRelationKey powIdentityAddIdentity.1 hsizeHbound

theorem hcontContinuous_2 : WeierstrassCurveMaxCondition :=
  maxMaxPos hcontContinuous

theorem corollariesInProof_34 : WeierstrassCurvePeriodPairCondition_3 :=
  maxLeMaxOfLeLeft weierstrassPExceptAnalyticAt

theorem icoIciSumIdentity : QualitativeNaturalAbcCondition_4 :=
  corollariesInProof_322 baseChangeLFunction corollariesCorollariesPrime corollariesPrime_2
    corollariesPrime corollariesPrimeHconstLat neZeroDifferentiable neZeroSummable
    modularGroupLIdentity chebyshevNonnegLog icoIci
    (ofComplexInProof_4 icoIci injOnOfComplex) injOnOfComplex icoIciErrImp
    liftCondition_96 maxGamma factorialExp absNonnegLeAbsSelf
    maxEqZeroOrPos minLtMin_5 maxFactorial_5 hCoeffInProof_2
    cRelationKey powIdentityAddIdentity.1 hsizeHbound powIdentityAddIdentity.2.2.1
    sumIdentity_160 hdiscHsize hCoeffHCmax hcontContinuous_2
    logMulPos_3 (fun habc ↦ (hcontContinuous_5 habc).2.1)
    (fun habc ↦ hpropHdetHsubDepth (oneBound_152 habc))
    (fun habc ↦ rangeFilter_35 (oneBound_152 habc))

theorem icoIciHcontContinuous : WeierstrassCurvePeriodPairCondition_15 :=
  hCoeffMax baseChangeLFunction corollariesCorollariesPrime icoIci_4
    hcontContinuous_2 corollariesInProof_34

theorem icoIci_3 : WeierstrassCurvePeriodPairCondition_25 :=
  hCoeffSubgroupEquiv baseChangeLFunction corollariesCorollariesPrime corollariesPrimeHconstLat
    icoIci_2 icoIciErrImp corollariesInProof_81

theorem oneBoundSumIdentity (habc : QualitativeNaturalAbc) : WeierstrassCurveIsGloballyMinimal_20 :=
  logMulPos_5 corollariesHsizeHbound powIdentityAddIdentity.2.2.1
    (hpropHdetHsubDepth (oneBound_152 habc)) sumIdentity_160

theorem corollariesInProof_439 : WeierstrassCurvePeriodPairCondition_23 :=
  weierstrassCurveMapC derivWeierstrassPDerivWeierstrass weierstrassPExceptAnalyticAt

theorem corollariesInProof_152 : WeierstrassCurveCuspFormCondition_2 :=
  corollariesInProof_308 neZeroDifferentiable neZeroSummable modularGroupLIdentity

theorem hCoeffIcoIci : QualitativeNaturalAbcCondition_35 := fun habc ↦
  ⟨hCoeffInProof_4 baseChangeLFunction corollariesCorollariesPrime corollariesPrime_2
      corollariesPrime corollariesPrimeHconstLat corollariesInProof_152 chebyshevNonnegLog
      icoIci_4 (hcontContinuous_5 habc).2.1 corollariesHsizeHbound
      (rangeFilter_35 (oneBound_152 habc))
      (corollariesInProof_224 cRelationKey powIdentityAddIdentity.1 hsizeHbound
        powIdentityAddIdentity.2.2.1 (hpropHdetHsubDepth (oneBound_152 habc))
        sumIdentity_160 hdiscHsize),
    oneBoundSumIdentity habc⟩

end Corollaries
