import OwnAbc.Audit
import P.AbcPolynomialMethod.TowerConstants.ArithmeticPrimeCondition

/-!
# Step 7, round 2, piece 3 (a): the clean prime `q` and its exponent `m`, ours

Release: `LevelLevelData.BaseAlgebraMapCondition.valuationConditionDvdFinrankBound`
(`LevelPackages/ValuationConditionDvdFinrankBound.lean`), the heart of the choice of `q` (`existsDepFinrankBound`).
Human proof: Lemma 7.3.2 of `part1-steps-6-7.md` (marked [S] there).

`cleanPrime_of` has the release statement. Its hypotheses:
* (Col) for each column pair `x = (β, i)` (at most `Q¹⁵`), the column operation `v ↦ v + P^m·v'` is a
  distance-controlled renaming of `m·y_p` at all window primes outside `μ` of them (release: the K-package lemma
  `BaseAlgebraMapCondition.levelLog`, from the field `levelInProof_9`, applied to the private column datum
  `depInProof_109`);
* (Tr) for each weight vector `ω`, the scalar column image of `Q²⁴·y₀` against `Θ(ω)` is `≤ η` outside `rootAck₂`
  primes (release: `transfer`, the 4th component of `leRflHyPrimes`);
* (W) the column weights `depInProof_35 (β, i) = r₂₂ + i·l₂` (`depEqAdd`), `depInProof_29 ≤ Q¹³ + 1` (`oneLePow_4`),
  `#columns ≤ Q¹⁵` (`cardBound_13`) — carrier bookkeeping.
The K-package numerics are read from the fields of `AddBoundPowBoundLevelLamLevelData` (projections).

**Plain math.** Exceptional window primes: `≤ Q¹⁵ μ` (Col, union over columns), `≤ Q·rootAck₂ ≤ Q¹⁵ μ` (Tr, union
over `ω`), `≤ 2QJ ≤ 2μ` dividing `M` (`|M| ≤ e^{QJ}`). Since `(2Q¹⁵ + 2) μ ≤ Q⁶⁰ μ < #window`, pigeonhole gives `q`.
Put `m = ⌊(l₂ − r₁₅)/log q⌋`. Then `m log q ≤ l₂ − r₁₅` (hi), `m log q > l₂ − r₁₅ − log q ≥ l₂ − J/Q⁶⁰` (lo, as
`r₁₅ + log q ≤ r₁₅ + r₁₈ ≤ J/Q⁶⁰`), `m ≥ 1` (as `log q ≤ r₁₈ ≤ l₂ − r₁₅`), and every column step has room:
`m log q + (r₂₂ + i l₂) + r₁₅ ≤ r₂₂ + (i+1) l₂`, so (Col) at `q` gives the `step` field.
-/

open scoped NNReal BigOperators
noncomputable section

open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic ExplicitBounds
  ExplicitBounds.PrimeLevels
open Arithmetic.G (FamElimInrDepNilData)

namespace OwnAbc.S07R2Select.CleanQ

/-! ### Prime calculus (round 1's `PrimeSets`, same proofs) -/

theorem mono : PrimesCondition_5 := by
  intro A d n S m m' q q' h hm hq
  obtain ⟨B, hB, hBq⟩ := h
  exact ⟨B, le_trans hB hm, fun P hP hPB => hq P hP (hBq P hP hPB)⟩

theorem and2 : PrimesCondition_7 := by
  intro A d n S m m' q q' h h'
  classical
  obtain ⟨B, hB, hBq⟩ := h
  obtain ⟨B', hB', hBq'⟩ := h'
  refine ⟨B ∪ B', ?_, fun P hP hPB => ⟨hBq P hP fun h => hPB (Finset.mem_union_left _ h),
    hBq' P hP fun h => hPB (Finset.mem_union_right _ h)⟩⟩
  have : ((B ∪ B').card : ℝ) ≤ B.card + B'.card := by exact_mod_cast Finset.card_union_le B B'
  linarith

theorem andFin : PrimesCardCondition_9 := by
  intro A d n S ι s m r h
  classical
  choose! B hB hBr using h
  refine ⟨s.biUnion B, ?_, fun P hP hPB i hi => hBr i hi P hP fun h => hPB (Finset.mem_biUnion.2 ⟨i, hi, h⟩)⟩
  have h1 : ((s.biUnion B).card : ℝ) ≤ ∑ i ∈ s, ((B i).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
  have h2 : ∑ i ∈ s, ((B i).card : ℝ) ≤ ∑ _i ∈ s, m := Finset.sum_le_sum hB
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  linarith

theorem pigeon : PrimesCardCondition_8 := by
  intro A d n S m q h hm
  obtain ⟨B, hB, hBq⟩ := h
  have hlt : B.card < S.idealNeZero.card := by
    have : (B.card : ℝ) < S.idealNeZero.card := lt_of_le_of_lt hB hm
    exact_mod_cast this
  obtain ⟨P, hP, hPB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨P, hP, hBq P hP hPB⟩

theorem all : PrimesCondition_6 := by
  intro A d n S q h
  exact ⟨∅, by simp, fun P hP _ => h P hP⟩

theorem two_pow_card_primeFactors_le {N : ℕ} (hN : N ≠ 0) : 2 ^ N.primeFactors.card ≤ N := by
  have h1 : 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  exact le_trans h1 (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd N))

theorem divisors : ExpIsUnitCondition_2 := by
  intro A d n S u T hu hT
  classical
  set B := S.idealNeZero.filter fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ u
  refine ⟨B, ?_, fun P hP hPB => ?_⟩
  · have hN : u.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hu
    have hBω : B.card ≤ u.natAbs.primeFactors.card := by
      refine Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ)) (fun P hP => ?_) ?_
      · have hd := (Finset.mem_filter.1 hP).2
        exact Nat.mem_primeFactors.2 ⟨P.2, Int.natCast_dvd.1 hd, hN⟩
      · intro P _ P' _ h
        exact Subtype.ext h
    have hpow : (2 : ℝ) ^ B.card ≤ |(u : ℝ)| := by
      have h1 : 2 ^ B.card ≤ u.natAbs := le_trans (Nat.pow_le_pow_right (by norm_num) hBω)
        (two_pow_card_primeFactors_le hN)
      have h2 : ((2 ^ B.card : ℕ) : ℝ) ≤ (u.natAbs : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_natAbs] at h2
      push_cast at h2
      simpa [Int.cast_abs] using h2
    have hlog : (B.card : ℝ) * Real.log 2 ≤ T := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ B.card := by positivity
      have := Real.log_le_log hpos (le_trans hpow hT)
      rw [Real.log_pow, Real.log_exp] at this
      exact this
    have hl2 := Real.log_two_gt_d9
    have hc0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
    nlinarith
  · have hnd : ¬ ((P : ℕ) : ℤ) ∣ u := fun h => hPB (Finset.mem_filter.2 ⟨hP, h⟩)
    refine ⟨hnd, ?_⟩
    have hpr : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp P.2
    have hcop : IsCoprime ((P : ℕ) : ℤ) u := (Irreducible.coprime_iff_not_dvd hpr.irreducible).2 hnd
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    push_cast
    exact hcop.pow_left


/-! ### The clean prime (ours) -/

section Clean
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

/-- The predicate "the column operation at `x` is a controlled renaming at `P`" (the exceptional-set content of
(Col)). -/
def ColGood (R : DepSubmoduleDisjointSpanDepData K dep τ) (x : DepCarrier_2 K dep) (P : Nat.Primes) : Prop :=
  (x.2 : ℕ) + 1 ≤ depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity x.1) → ∀ m : ℕ,
    m * Real.log (P : ℕ) + depInProof_35 K dep (zModGtSub K dep x.1 x.2) + K.realInProof_15 ≤
      depInProof_35 K dep (zModGtSub K dep x.1 ((x.2 : ℕ) + 1)) →
    m * Real.log (P : ℕ) ≤ K.J → SubgroupEquivDistCondition (A := A) (q := P) R.Z
      ((A.pl P).isUnitIffEval ((m : ℝ≥0) • R.yp))
      (fun v => Function.update v (zModGtSub K dep x.1 ((x.2 : ℕ) + 1))
        (v (zModGtSub K dep x.1 ((x.2 : ℕ) + 1)) + ((P : ℕ) : ℤ) ^ m * v (zModGtSub K dep x.1 x.2)))
      (K.π / (K.Q : ℝ) ^ 20) (m * K.logFinrank_3 59)

/-- **Lemma 7.3.2, the clean prime `q` and its exponent `m`, ours.** Release statement of
`valuationConditionDvdFinrankBound`. -/
theorem cleanPrime_of (hN : K.AddBoundPowBoundLevelLamLevelData) (R : DepSubmoduleDisjointSpanDepData K dep τ)
    -- (Col)
    (hcol : ∀ x : DepCarrier_2 K dep, K.level.PrimesCardCondition_2 K.μ (ColGood R x))
    -- (Tr)
    (htr : ∀ ω : ι → ℝ≥0, K.level.PrimesCardCondition_2 K.level.rootAck_2 fun P =>
      A.scalarColumnImage P (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.level.η)
    -- (W) carrier bookkeeping
    (hgap : ∀ (β : FamElimInrDepNilData dep) {i : ℕ}, i ≤ K.Q ^ 13 + 1 →
      depInProof_35 K dep (zModGtSub K dep β i) = K.realInProof_22 + i * K.levelInProof_2)
    (hdep : ∀ l, depInProof_29 K τ l ≤ K.Q ^ 13 + 1)
    (hU : Fintype.card (DepCarrier_2 K dep) ≤ K.Q ^ 15)
    -- the release statement
    (finrankBound_7 : List (ι → ℝ≥0)) (M : ℤ) (hFinrankBoundBound : finrankBound_7.length ≤ K.Q)
    (hM : M ≠ 0) (hMle : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ (q : Nat.Primes) (m : ℕ), ValuationCondition_4 R q m ∧ ¬ ((q : ℕ) : ℤ) ∣ M ∧
      ∀ ω ∈ finrankBound_7, R.ScalarColumnImageLevelCondition q ω := by
  classical
  -- numerics from the K-package fields
  have hQ100 : (100 : ℝ) ≤ K.Q := by exact_mod_cast hN.hLe_4
  have hQpos : (0 : ℝ) < K.Q := by linarith
  have hJ : (K.Q : ℝ) ^ 60 ≤ K.J := hN.powBoundInProof_9
  have hQ60 : (1 : ℝ) ≤ (K.Q : ℝ) ^ 60 := one_le_pow₀ (by linarith)
  have hJpos : 0 < K.J := by linarith
  have hμ0 : 0 ≤ K.μ := hN.lamBinEntropy_2.1.trans hN.lamBinEntropy_2.2.1
  have hQ15 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ K.Q) (show 1 ≤ 15 by norm_num)
  have hQJ : (K.Q : ℝ) * K.J ≤ K.μ := by
    have h20 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 20 := by
      simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ K.Q) (show 1 ≤ 20 by norm_num)
    have hD := hN.lamBinEntropy_2.2.2
    have hJD : K.J ≤ K.D₀ := hN.low.2.2.1
    have hη : K.level.η ≤ 1 / (K.Q : ℝ) ^ 60 := hN.trace.2
    have hηpos : K.level.η * K.μ ≤ K.μ := by
      have : K.level.η ≤ 1 := hη.trans (by rw [div_le_one (by positivity)]; exact hQ60)
      nlinarith [mul_le_mul_of_nonneg_right this hμ0]
    have hQ20pos : (0 : ℝ) ≤ (K.Q : ℝ) ^ 20 := by positivity
    nlinarith [mul_le_mul h20 hJD hJpos.le hQ20pos]
  -- the three exceptional families and the pigeonhole
  have h1 := andFin K.level (Finset.univ : Finset (DepCarrier_2 K dep)) K.μ (fun x => ColGood R x)
    (fun x _ => hcol x)
  have h2 := andFin K.level finrankBound_7.toFinset K.level.rootAck_2 _ (fun ω _ => htr ω)
  have h3 := divisors K.level M (K.Q * K.J) hM (by simpa [Int.cast_abs] using hMle)
  have hall := and2 K.level _ _ _ _ (and2 K.level _ _ _ _ h1 h2) h3
  have hU' : ((Finset.univ : Finset (DepCarrier_2 K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast hU
  have hC : (finrankBound_7.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le finrankBound_7).trans hFinrankBoundBound) hQ15
  have hcount : ((Finset.univ : Finset (DepCarrier_2 K dep)).card : ℝ) * K.μ +
      (finrankBound_7.toFinset.card : ℝ) * K.level.rootAck_2 + 2 * (K.Q * K.J) < K.level.idealNeZero.card := by
    refine lt_of_le_of_lt ?_ hN.logBound
    have e1 := mul_le_mul_of_nonneg_right hU' hμ0
    have e2 := mul_le_mul hC hN.lamBinEntropy_2.2.1 hN.lamBinEntropy_2.1 (by positivity)
    have e3 : 2 * (K.Q : ℝ) ^ 15 + 2 ≤ (K.Q : ℝ) ^ 60 := by
      have h45 : (K.Q : ℝ) ^ 15 * 100 ≤ (K.Q : ℝ) ^ 15 * (K.Q : ℝ) ^ 45 := by
        have : (100 : ℝ) ≤ (K.Q : ℝ) ^ 45 := le_trans hQ100
          (by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ K.Q) (show 1 ≤ 45 by norm_num))
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have : (K.Q : ℝ) ^ 60 = (K.Q : ℝ) ^ 15 * (K.Q : ℝ) ^ 45 := by ring
      have h15 : (1 : ℝ) ≤ (K.Q : ℝ) ^ 15 := one_le_pow₀ (by linarith)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right e3 hμ0]
  obtain ⟨q, hq, ⟨hqS, hqC⟩, hqM, -⟩ := pigeon K.level _ _ hall hcount
  -- the exponent m
  have hlq : Real.log (q : ℕ) ≤ K.level.realInProof_18 := (K.level.hLogBound_17 q hq).2
  have hLq : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  obtain ⟨hr15, hr18, hrJ, -, -⟩ := hN.powLeLog
  have hl2 : K.levelInProof_2 = K.J / (K.Q : ℝ) ^ 13 := rfl
  have h60_13 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J / (K.Q : ℝ) ^ 13 :=
    div_le_div_of_nonneg_left hJpos.le (by positivity)
      (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ K.Q) (by norm_num))
  have hl2J : K.levelInProof_2 ≤ K.J := by
    rw [hl2]; exact div_le_self hJpos.le (one_le_pow₀ (by linarith))
  set m := ⌊(K.levelInProof_2 - K.realInProof_15) / Real.log (q : ℕ)⌋₊
  have hpos : 0 ≤ (K.levelInProof_2 - K.realInProof_15) / Real.log (q : ℕ) :=
    div_nonneg (by rw [hl2]; linarith) hLq.le
  have hhi : (m : ℝ) * Real.log (q : ℕ) ≤ K.levelInProof_2 - K.realInProof_15 :=
    (le_div_iff₀ hLq).1 (Nat.floor_le hpos)
  have hlo : K.levelInProof_2 - K.realInProof_15 < ((m : ℝ) + 1) * Real.log (q : ℕ) :=
    (div_lt_iff₀ hLq).1 (Nat.lt_floor_add_one _)
  have hmpos : 0 < m := Nat.floor_pos.2 ((one_le_div hLq).2 (by rw [hl2]; linarith))
  refine ⟨q, m, ⟨hq, hmpos, by linarith, hhi, fun β i hi => ?_⟩, hqM,
    fun ω hω => hqC ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (hdep _))
  have hstep : (m : ℝ) * Real.log (q : ℕ) + depInProof_35 K dep (zModGtSub K dep β i) + K.realInProof_15 ≤
      depInProof_35 K dep (zModGtSub K dep β (i + 1)) := by
    rw [hgap β hi1.le, hgap β hi1]
    push_cast
    linarith
  exact hqS ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ hstep (by linarith)

/-- Consistency: the release's lemmas discharge (Tr) and (W); (Col) from `levelLog` given the column datum
(release private `depInProof_109`, taken here as the hypothesis `hdat`). -/
theorem cleanPrime_imported (h : K.BaseAlgebraMapCondition) (hs : DepCardDepData K dep τ)
    (R : DepSubmoduleDisjointSpanDepData K dep τ)
    (hdat : ∀ (β : FamElimInrDepNilData dep) (i : ℕ), i + 1 ≤ depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β) →
      K.FactorialBoundCardCompletionData R.Z (depInProof_35 K dep) (zModGtSub K dep β (i + 1)) (zModGtSub K dep β i)
        (depInProof_61 K dep τ) R.yp)
    (finrankBound_7 : List (ι → ℝ≥0)) (M : ℤ) (hFinrankBoundBound : finrankBound_7.length ≤ K.Q)
    (hM : M ≠ 0) (hMle : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ (q : Nat.Primes) (m : ℕ), ValuationCondition_4 R q m ∧ ¬ ((q : ℕ) : ℤ) ∣ M ∧
      ∀ ω ∈ finrankBound_7, R.ScalarColumnImageLevelCondition q ω := by
  obtain ⟨-, -, -, transfer, -⟩ := SubalgebraDifferentiableOnCondition.leRflHyPrimes
  have hN := h.levelInProof_4
  have hy₀ : K.level.NumberFieldLogHeightCondition_3 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) :=
    (R.depInProof_9.1.valuationLeSize hN (K.Q ^ 24)).low hN
      (by rw [mul_one]; exact Nat.pow_le_pow_right (by have := hN.hLe_4; omega) (by norm_num))
  refine cleanPrime_of hN R (fun x => ?_) (fun ω => ?_) (fun β _ hi => depEqAdd β hi) (fun l => (oneLePow_4 hs l).2.1)
    (cardBound_13 hN hs).2.1 finrankBound_7 M hFinrankBoundBound hM hMle
  · by_cases hx : (x.2 : ℕ) + 1 ≤ depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity x.1)
    · exact mono K.level _ _ _ _ (h.levelLog (hdat x.1 x.2 hx)) le_rfl fun P _ hP _ => hP
    · exact mono K.level 0 _ _ _ (all K.level _ fun P _ hP => absurd hP hx) hN.valueNonneg_10 fun P _ hP => hP
  · exact mono K.level _ _ _ _ (transfer K.level _ _ hy₀ ((R.depMatrix ω).1.low hN (hN.oneLePow_3 60))) le_rfl
      fun P _ hP => hP.1

end Clean

end OwnAbc.S07R2Select.CleanQ


/-! ## Audit (same definitions as `OwnAbc/S07Degree`; `#audit_proof` = repository theorems beyond the statement's
vocabulary) -/

open Lean Meta Elab Command in
def OwnAbc.S07R2Select.CleanQ.repoThms (env : Environment) (c : Name) : NameSet := Id.run do
  let cl := OwnAbc.Audit.closure env c
  let mut out : NameSet := {}
  for n in cl do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless OwnAbc.Audit.isRepoModule mod do continue
    if let some (.thmInfo _) := env.find? n then
      unless n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" ||
          env.isProjectionFn n do
        out := out.insert n
  return out

open Lean Meta Elab Command in
def OwnAbc.S07R2Select.CleanQ.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
  let some ci := env.find? c | return {}
  let mut seen : NameSet := {}
  let mut stack : Array Name := ci.type.getUsedConstants
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for d in ci.type.getUsedConstants do
        unless seen.contains d do stack := stack.push d
      if let some v := ci.value? (allowOpaque := true) then
        for d in v.getUsedConstants do
          unless seen.contains d do stack := stack.push d
      if let .inductInfo iv := ci then
        for d in iv.ctors do
          unless seen.contains d do stack := stack.push d
  let mut out : NameSet := {}
  for n in seen do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless OwnAbc.Audit.isRepoModule mod do continue
    if let some (.thmInfo _) := env.find? n then
      unless n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" ||
          env.isProjectionFn n do
        out := out.insert n
  return out

open Lean Meta Elab Command in
elab "#audit_proof_Q " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R2Select.CleanQ.repoThms env c
    let sb := OwnAbc.S07R2Select.CleanQ.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 25}"

#audit_ours OwnAbc.S07R2Select.CleanQ.andFin
#audit_ours OwnAbc.S07R2Select.CleanQ.divisors
#audit_proof_Q OwnAbc.S07R2Select.CleanQ.cleanPrime_of
#audit_proof_Q OwnAbc.S07R2Select.CleanQ.cleanPrime_imported
#audit_proof_Q ExplicitBounds.PrimeLevels.LevelLevelData.BaseAlgebraMapCondition.valuationConditionDvdFinrankBound
#audit_proof_Q ExplicitBounds.PrimeLevels.LevelLevelData.BaseAlgebraMapCondition.levelLog
#audit_proof_Q ExplicitBounds.SubalgebraDifferentiableOnCondition.leRflHyPrimes
#audit_proof_Q ExplicitBounds.PrimeLevels.depEqAdd
#audit_proof_Q ExplicitBounds.PrimeLevels.oneLePow_4
#print axioms OwnAbc.S07R2Select.CleanQ.cleanPrime_of
#print axioms OwnAbc.S07R2Select.CleanQ.cleanPrime_imported
