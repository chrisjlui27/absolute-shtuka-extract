import P.AbcPolynomialMethod.AbcOverRationals.RationalAbcTheorem
import Statements.AbcInequalityRationals

/-!
# The seam between Alpöge's "geometry" and rational abc

The released proof of `AbcInequalityRationals` uses the existence of an
`ArithmeticGaussianGeometry` at exactly one place: `maxIdentity_39`
(`P/AbcPolynomialMethod/TowerConstants/ArithmeticCondition2.lean`), which obtains one via
`G.nonempty_binaryGaussianModel` and `nonempty_arithmeticGaussianGeometry_of_binaryModel`.
Below, the three theorems on that path are copied with the geometry `A` turned into a hypothesis,
so `abc_of_arithmeticGaussianGeometry` says: **one Arithmetic Gaussian Geometry ⇒ rational abc**,
and `Seam/Check.lean` verifies that its proof term never mentions the existence chain.
-/

noncomputable section
namespace Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits E E.WidthExponentTheory

theorem maxIdentity_39_of (A : ArithmeticGaussianGeometry) (scale : LogArithmeticCondition) (hL : LogCardCondition_4) {T : FinDecDepRulesData} {maxIdentity : T.V → ℝ}
    {s : PrimePowerModules.UltrafilterTendstoAtTopRepData} {m Q₀ : ℕ} {J : ℝ} (hyp : AtomRulesTheory.OrderReductionHypotheses T s m) (hl : ∀ r ∈ T.rules, 0 ≤ maxIdentity r.z ∧ maxIdentity r.z ≤ T.k)
    (hJImpl : arithmeticInProof_7 T.n m ≤ J) (inrInProof_38 : (100 * m ^ 3) ^ 12 ≤ Q₀) : PrimeNeZeroCondition_39 T maxIdentity s m Q₀ J := by
  obtain ⟨d⟩ := nonempty_arakelovDegree A
  obtain ⟨-, n0, hQ, hMulLeQ⟩ := ExplicitBounds.PrimeLevels.powBoundInProof_74 hyp
  have expIdentity : 10 ^ 6 * (ExplicitBounds.maxInProof_18 2000 T.n + 1) ^ 3 ≤ (100 * m ^ 3) ^ 200 := by
    generalize 100 * m ^ 3 = Q at hQ hMulLeQ
    have h₁ : ExplicitBounds.maxInProof_18 2000 T.n + 1 ≤ Q * Q := le_trans (by unfold ExplicitBounds.maxInProof_18; omega) (Nat.mul_le_mul_right Q hQ)
    calc 10 ^ 6 * (ExplicitBounds.maxInProof_18 2000 T.n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, elimInProof_170, hK, depth⟩ := scale T.n (((100 * m ^ 3 : ℕ) : ℝ) ^ 200) J n0
    (one_le_pow₀ (by exact_mod_cast le_trans (by norm_num) hQ)) (le_of_eq_of_le (by
      simp only [arithmeticInProof_7, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]) hJImpl)
  have hT : 10 ^ 6 * ((ExplicitBounds.maxInProof_18 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ elimInProof_170
    rw [← Nat.cast_pow (100 * m ^ 3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 expIdentity)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := ExplicitBounds.PrimeLevels.insertRangeLePow (containsSpecialLinearMax hT hK (logLeT_2 n0 hT hK depth)) hQ hMulLeQ elimInProof_170
  obtain ⟨S, num, factorialBound, sizes⟩ := hL d (ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.degLog_2 d) T.n J t _ n0 hT hK depth s₁ s₂
  exact preTol ⟨num, factorialBound, hQ, n0, hMulLeQ, elimInProof_170, sizes⟩ hyp hl ((Nat.cast_nonneg _).trans hJImpl) inrInProof_38

theorem arithmeticCondition_19_of (A : ArithmeticGaussianGeometry) : ArithmeticCondition_125 := fun scale hL T _ _ m _ hyp hl hJImpl =>
  have hQ := (ExplicitBounds.PrimeLevels.powBoundInProof_74 hyp).2.2.1
  maxIdentity_39_of A scale @hL hyp hl hJImpl
    (((Nat.pow_le_pow_right (by omega) (by norm_num)).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans
      (Nat.le_self_pow (by unfold maxInProof_5; omega) _))


open RationalAbc in
/-- The geometry's whole output for abc: a uniform budget for the integer prime-vanishing criterion. -/
theorem budget_of_geometry (A : ArithmeticGaussianGeometry) :
    RationalAbc.UniformCriterionBudget IntegerPrimeVanishingCriterion (towerConstantsSize arithmeticInProof_7) :=
  cardCondition_9 WittCoordinateVanishing.arithmeticInProof_46 @primeConditionDepCoeff cardLeSelfPow
    ExplicitBounds.AtomDepTheory_2.letILarge ExplicitBounds.IntegerPointReduction.constantHInProof
    (arithmeticCondition_19_of A maxUnfold (arithmeticCondition_10 @E.WidthExponentTheory.arithmeticInProof_60))

open RationalAbc in
theorem abc_and_logRadical_of_geometry (A : ArithmeticGaussianGeometry) :
    AbcStatement.AbcInequality ∧ AbcStatement.LogarithmicRadicalBound := by
  have hU : RationalAbc.UniformCriterionBudget IntegerPrimeVanishingCriterion (towerConstantsSize arithmeticInProof_7) :=
    cardCondition_9 WittCoordinateVanishing.arithmeticInProof_46 @primeConditionDepCoeff cardLeSelfPow
      ExplicitBounds.AtomDepTheory_2.letILarge ExplicitBounds.IntegerPointReduction.constantHInProof
      (arithmeticCondition_19_of A maxUnfold (arithmeticCondition_10 @E.WidthExponentTheory.arithmeticInProof_60))
  have above := (ExplicitBounds.EffectiveInequalities.RationalAbc.logRadicalBound_of_uniform_budget ExplicitBounds.EffectiveInequalities.RationalAbc.expIdentityLogBound ExplicitBounds.EffectiveInequalities.RationalAbc.depthBoundDepth (ExplicitBounds.EffectiveInequalities.RationalAbc.sizeValue ChartVanishingPolynomial.primeCharP_7 WittCoordinateVanishing.elim)
      (ExplicitBounds.EffectiveInequalities.RationalAbc.logRadicalBound_of_vanishing_and_certificate ExplicitBounds.EffectiveInequalities.RationalAbc.hQLeOfAddLeRight (ExplicitBounds.EffectiveInequalities.RationalAbc.smallRadicalEncoding_of_primePowerGrouping ExplicitBounds.EffectiveInequalities.RationalAbc.group_prime_powers_with_radical_bound)
        (ExplicitBounds.EffectiveInequalities.RationalAbc.hkLeSelfPow ExplicitBounds.EffectiveInequalities.RationalAbc.arithmeticInProof_103 (ExplicitBounds.EffectiveInequalities.RationalAbc.finrankBoundLeMulOfPosLeft ExplicitBounds.EffectiveInequalities.RationalAbc.arithmeticInProof_103 (ExplicitBounds.EffectiveInequalities.RationalAbc.outPrime_10 ExplicitBounds.EffectiveInequalities.RationalAbc.aevalIdentityAeval_2 ExplicitBounds.EffectiveInequalities.RationalAbc.leRflUnivSig))))) _ hU
  exact ⟨abcStatementNaturalInequalityAt above (sizeHeight ExplicitBounds.EffectiveInequalities.RationalAbc.cardInProof depthSuccLeSucc) ExplicitBounds.EffectiveInequalities.RationalAbc.abc_of_logRadicalBoundAbove,
    fun a b c ha hb hab e hc hl => by
      simpa using towerIdealMembership above (sizeHeight ExplicitBounds.EffectiveInequalities.RationalAbc.cardInProof depthSuccLeSucc) ExplicitBounds.EffectiveInequalities.RationalAbc.logLogPos a b c ha hb hab e hc (by simpa using hl)⟩

/-- **Rational abc from a single Arithmetic Gaussian Geometry.** -/
theorem abc_of_arithmeticGaussianGeometry (A : ArithmeticGaussianGeometry) : AbcStatement.AbcInequality :=
  (abc_and_logRadical_of_geometry A).1

/-- The same, from bare existence. -/
theorem abc_of_nonempty (h : Nonempty ArithmeticGaussianGeometry) : AbcStatement.AbcInequality :=
  h.elim abc_of_arithmeticGaussianGeometry

end Arithmetic.AbcPolynomialMethod
