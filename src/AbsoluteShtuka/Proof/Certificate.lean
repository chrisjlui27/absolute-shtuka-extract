import AbsoluteShtuka.Proof.Encoding
import AbsoluteShtuka.Proof.WittDerivative
import AbsoluteShtuka.Proof.Criterion
import AbsoluteShtuka.Proof.Constants
import P.AbcPolynomialMethod.AuxiliaryBinaryForms.DetRemMap
import P.AbcPolynomialMethod.ExplicitBoundsAssembly.SizeValue
import P.AbcPolynomialMethod.ExplicitBoundsAssembly.HradNotLt
import P.AbcPolynomialMethod.ExplicitBoundsAssembly.HQLeOfAddLeRight
import P.AbcPolynomialMethod.ExplicitBoundsAssembly.HkLeSelfPow
import P.AbcPolynomialMethod.ExplicitBoundsAssembly.Arithmetic
import P.AbcPolynomialMethod.ExplicitBoundsAssembly.FinrankBoundLeMulOfPosLeft
import P.AbcPolynomialMethod.ExplicitBoundsAssembly.HomOfLE
import P.AbcPolynomialMethod.ExplicitBoundsAssembly.AevalIdentityAeval
import P.AbcPolynomialMethod.ExplicitBoundsAssembly.LeRflUnivSig
import P.AbcPolynomialMethod.ExplicitBoundsAssembly.LogRadicalBoundOfUniformBudget

/-!
# §5 Certificate and contradiction

Readable proof, §5 "Certificate and contradiction: count, eliminate, Taylor split, certificate, contradiction".

Fix `j ≥ 2` and a triple with `log rad(abc) ≤ (1 − 1/j) log c` and `log c` above the cutoff. The argument is:

1. **Count** (`auxiliaryForm`). A Siegel-type count gives a nonzero auxiliary form `P` in two Witt variables of
   length `m + 1`, in the low-weight space, vanishing to the prescribed order along the factor loci.
2. **Eliminate** (`stageSpaceNonzero`). `wittElimination` (§3) turns `P` into a nonzero homogeneous `h` of degree
   `≤ κ = eliminantDegree 2 m N` in its derivative ideal: the stage spaces of the criterion are nonzero.
3. **Certificate** (`certificate_mem_nullSpace`). For every prime `p > k`, `(b(a+b))^(2κ+1)`, i.e.
   `(X₁ (X₀ + X₁))^(2κ+1)` in Witt coordinates, lies in the stage-2 null space. The Taylor split of the factor
   evaluations (`placeCarrier`, `sigInProof`) bounds how weights grow along the way.
4. **Contradiction** (`criterion_gives_radicalBound`). The criterion (§4), applied to the encoded point
   (§2, `encodingPolynomialsAdmissible` checks the height hypotheses), gives a good `p > k`; at it the certificate
   vanishes at `(a, b)`, so `p ∣ b(a+b)`, which the choice `M = bc` forbids. Hence `log rad(abc) > (1 − 1/j) log c`.

`radicalBound_of_budget` is the whole of §5 as one implication: a criterion budget `F` gives the radical bound for
every `j ≥ 2` above the cutoff `B_j(F)`.

| readable name | release name |
|---|---|
| `auxiliaryForm` | `Arithmetic.ChartVanishingPolynomial.primeCharP_7` |
| `stageSpaceNonzero` | `…RationalAbc.sizeValue primeCharP_7 elim` |
| `encodingPolynomialsAdmissible` | `…RationalAbc.hQLeOfAddLeRight` |
| `certificate_mem_nullSpace` | `hkLeSelfPow arithmeticInProof_103 (finrankBoundLeMulOfPosLeft … (outPrime_10 aevalIdentityAeval_2 leRflUnivSig))` |
| `criterion_gives_radicalBound` | `…RationalAbc.logRadicalBound_of_vanishing_and_certificate` |
| `radicalBound_of_budget` | `…RationalAbc.logRadicalBound_of_uniform_budget` |
-/

namespace AbsoluteShtuka.Proof
open ExplicitBounds.EffectiveInequalities.RationalAbc

/-- **Count.** A nonzero auxiliary form with the prescribed weights and vanishing orders exists in every
characteristic-`p` field, given the counting data `ParWidthFactorialBoundTestData`. -/
abbrev AuxiliaryForm : Prop := Arithmetic.ChartVanishingPolynomial.PrimeCharPCondition_6

theorem auxiliaryForm : AuxiliaryForm := Arithmetic.ChartVanishingPolynomial.primeCharP_7

/-- **Count + eliminate.** The criterion's stage spaces are nonzero at eliminant degree `κ = eliminantDegree 2 m N`. -/
abbrev StageSpaceNonzero : Prop := Arithmetic.RationalAbc.CardConditionFactorialCondition

theorem stageSpaceNonzero : StageSpaceNonzero := sizeValue auxiliaryForm wittElimination

/-- The factorization relations and stage factors of the encoding have degree `≤ k` and coefficient heights
`≤ J/Q` whenever `r² + 1 ≤ k` and `2Q ≤ J`. -/
abbrev EncodingPolynomialsAdmissible : Prop := Arithmetic.RationalAbc.ArithmeticCondition_62

theorem encodingPolynomialsAdmissible : EncodingPolynomialsAdmissible := hQLeOfAddLeRight

/-- **Certificate.** For every prime `p > k`, `(X₁ (X₀ + X₁))^(2κ+1)` lies in the stage-2 null space at `p`. -/
abbrev CertificateInNullSpace : Prop := Arithmetic.RationalAbc.PrimePlaceCarrierCondition_3

theorem certificate_mem_nullSpace : CertificateInNullSpace :=
  hkLeSelfPow arithmeticInProof_103
    (finrankBoundLeMulOfPosLeft arithmeticInProof_103 (outPrime_10 aevalIdentityAeval_2 leRflUnivSig))

/-- **Contradiction.** The criterion at the encoding's shape, with `B ≥ 2`, gives `RadicalBoundAbove j B`. -/
abbrev CriterionGivesRadicalBound : Prop := Arithmetic.RationalAbc.PlaceCarrierPlaceCondition

theorem criterion_gives_radicalBound : CriterionGivesRadicalBound :=
  logRadicalBound_of_vanishing_and_certificate encodingPolynomialsAdmissible smallRadicalEncoding
    certificate_mem_nullSpace

/-- **§5 in one line.** A criterion budget `F` gives, for every `j ≥ 2`, the radical bound above the cutoff
`radicalCutoff F j`. -/
theorem radicalBound_of_budget (F : ℕ → ℕ → ℕ → ℕ → ℕ) (hF : CriterionBudget F) :
    ∀ j, 2 ≤ j → RadicalBoundAbove j (radicalCutoff F j) :=
  logRadicalBound_of_uniform_budget countingFits parametersAdmissible stageSpaceNonzero criterion_gives_radicalBound F hF

end AbsoluteShtuka.Proof
