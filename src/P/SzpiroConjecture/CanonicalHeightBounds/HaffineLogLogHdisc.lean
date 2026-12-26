import P.SzpiroConjecture.CanonicalHeightBounds.HEHaffine
import P.SzpiroConjecture.CanonicalHeightBounds.CorollariesCondition2
import P.SzpiroConjecture.CanonicalHeightBounds.HzeroWeierstrassCurve
import P.SzpiroConjecture.CanonicalHeightBounds.LogMaxHstep
import P.SzpiroConjecture.CanonicalHeightBounds.PowIdentityAddIdentity
import P.SzpiroConjecture.CanonicalHeightBounds.NormPosIffEqOrNe
import P.SzpiroConjecture.CanonicalHeightBounds.GcdGcdDvdLeft
import P.SzpiroConjecture.CanonicalHeightBounds.OneNeZeroXRep
import P.SzpiroConjecture.CanonicalHeightBounds.NotIsCoprimeZeroZero
import P.SzpiroConjecture.CanonicalHeightBounds.PowDivisibilityPowLePowRight
import P.SzpiroConjecture.CanonicalHeightBounds.PrimePadicValInt
import P.SzpiroConjecture.CanonicalHeightBounds.HpropHdet
import P.SzpiroConjecture.CanonicalHeightBounds.MaxLogMax
import P.SzpiroConjecture.CanonicalHeightBounds.CastRingHomMvPolynomial
import P.SzpiroConjecture.CanonicalHeightBounds.Corollaries4
import P.SzpiroConjecture.CanonicalHeightBounds.LogLogMax
import P.SzpiroConjecture.CanonicalHeightBounds.SubmoduleExtSublatticeSub
import P.SzpiroConjecture.CanonicalHeightBounds.HaffineLog
import P.SzpiroConjecture.CanonicalHeightBounds.LogMaxSubset
import P.SzpiroConjecture.CanonicalHeightBounds.OnePosLog
import P.SzpiroConjecture.CanonicalHeightBounds.PrimePadicValuation
import P.SzpiroConjecture.CanonicalHeightBounds.TotalWeightLog
import P.SzpiroConjecture.CanonicalHeightBounds.HsubDepth
import P.SzpiroConjecture.CanonicalHeightBounds.GcdDvdLeftGcdDvdRight
import P.SzpiroConjecture.CanonicalHeightBounds.SubEqAddNeg
import P.SzpiroConjecture.CanonicalHeightBounds.AddEquivOfBijective
import P.SzpiroConjecture.CanonicalHeightBounds.PushNot
import P.SzpiroConjecture.CanonicalHeightBounds.Corollaries
import P.SzpiroConjecture.CanonicalHeightBounds.LogHdisc
import P.SzpiroConjecture.CanonicalHeightBounds.RangeFilter
import P.SzpiroConjecture.CanonicalHeightBounds.HDPowIdentity
import P.SzpiroConjecture.CanonicalHeightBounds.Corollaries3

section

namespace Corollaries

theorem hpropHdetHsubDepth (h : PrimeConditionMaxCondition_2) : PrimeConditionIsOfFinAddOrder :=
  hEInProof_3 powIdentityAddIdentity oneNeZeroXRep gcdGcdDvdLeft
    normPosIffEqOrNe castRingHomMvPolynomial_2 hpropHdet
    powDivisibilityPowLePowRight gcdDvdLeftGcdDvdRight maxLogMax
    primePadicValInt notIsCoprimeZeroZero logMaxHstep
    subEqAddNeg_3 hsubDepth hzeroWeierstrassCurve
    primePadicValuation onePosLog submoduleExtSublatticeSub
    (corollariesInProof_281 powIdentityAddIdentity.1 logMaxSubset) h

theorem corollariesInProof_527 (h : PrimeConditionMaxCondition_2) : PrimeConditionIsOfFinAddOrder_9 :=
  logLogMax (hpropHdetHsubDepth h)

theorem hpropHdetHsubDepth_2 (h : PrimeConditionMaxCondition_2) : IsOfFinAddOrderAddOrderOfCondition_2 :=
  primeConditionFrame powIdentityAddIdentity oneNeZeroXRep gcdGcdDvdLeft
    normPosIffEqOrNe castRingHomMvPolynomial_2 hpropHdet
    powDivisibilityPowLePowRight gcdDvdLeftGcdDvdRight maxLogMax
    primePadicValInt notIsCoprimeZeroZero logMaxHstep
    subEqAddNeg_3 hsubDepth hzeroWeierstrassCurve
    primePadicValuation onePosLog corollariesInProof_272
    corollariesInProof_126 pushNotInProof_7 hDPowIdentity_2 h

theorem rangeFilter_35 (h : PrimeConditionMaxCondition_2) : IsOfFinAddOrderCardCondition_2 :=
  rangeFilter_34 oneNeZeroXRep (hpropHdetHsubDepth_2 h)

theorem rangeFilter_36 (h : PrimeConditionMaxCondition_2) (hL : LogMaxCondition_2) :
    PrimeConditionAddSubgroupCondition_2 :=
  corollariesInProof_330 hL (hpropHdetHsubDepth h)
    (logMaxHstep powIdentityAddIdentity.1 oneNeZeroXRep gcdGcdDvdLeft
      normPosIffEqOrNe)
    powIdentityAddIdentity.2.2.1 powIdentityAddIdentity.2.1 (rangeFilter_35 h)

theorem haffineLogLogHdisc (hM : WeierstrassCurveIsGloballyMinimal_2) (h : PrimeConditionMaxCondition_2) :
    WeierstrassCurveIsGloballyMinimal_24 :=
  haffineLog (hpropHdetHsubDepth h)
    (logHdisc hM addEquivOfBijective_2) powIdentityAddIdentity
    totalWeightLog

end Corollaries
