import OwnAbc.Audit
import P.LocalDegreesAtPrimes.PrimeWeightedDegrees.ArithmeticDataShare2
import P.LocalDegreesAtPrimes.PrimeWeightedDegrees.ArithmeticFinRange2
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.Row

/-!
# Step 7, round 2, piece 5: the base estimates behind the bound at 2000

Release files: `HpSumLeSum2.lean` (`eNNRealToRealNonneg` = LogDeg 90, `hpSumLeSum` = field `goodReduction`,
`degLog_3` = field `box`), `GeneralTypeAdjoin.lean` (`logLeDeg`, numerics `logBound_9`), `Row.lean` (row bound 160,
`oneLeLog_4`), `RangeEqLog.lean` + `ToTowerConstantsImpl.lean` (star 200), `StepBound.lean` (box lemma).

What is ours here (`#audit_proof` 0 beyond vocabulary; the numerics are `#audit_ours` 0 in full):

1. `logDeg_of` — LogDeg at any `C ≥ C₀` from `logLeDeg` at `C₀`: the degree of the section spaces, and the prime
   error `δ_P = local image defect of the Sylvester-type matrix at P`, whose weighted sum is bounded by the same
   inequality run with `deg ≤ 0`.
2. `goodReduction_of` — field `goodReduction` (E6) from `logLeDeg`: `err(P) := Σ_{j<2R} (rank jump of the j-th
   section space at P)`, bounded level by level by the image defect (`evalLeRange`), summed over `2R` levels (hence
   the factor `2 sumR`), plus the two local identities at a good-reduction prime (`powEqEval`, `distIdentity_31`).
3. `logDeg_numerics_90` — the numerics of LogDeg: the Hadamard cost `powLeAdd e (2R) ((2H)^(e−1)) =
   2R(e−1) log 2H + 3·lamBinEntropy(e + 4R)` is at most `(6 + 3·28) m² log(2Hm) = 90 m² log(2Hm)`.
4. `rowBound_of` — the row bound 160 (`oneLeLog_4`) from the one-step tower inequality (`towerBoundInProof_12`),
   its base case (`towerEqLog`) and the first-moment identity (`rangeEqAdd`): induction over the `2R` levels plus
   `row_numerics_160`: `2R · 4·(4R+1) log(2(4R+1)) ≤ 160 R² log 2R`.
5. `star_numerics_200` — the numerics of the star estimate: `2R · 5·(4R+1) log(2(4R+1)) ≤ 200 R² log 2R`
   (per level: `2·lamBinEntropy` from `coeffLeCard`, `3·lamBinEntropy` from the monomial row `hV`).
6. `box_of` — field `box` at `C ≥ 96` from the box lemma `stepBoundInProof_10` and Theorem 6.B (`degBoundInProof`,
   join cost 4): `96 = 24 · 4`.
-/

open scoped NNReal BigOperators
noncomputable section

open ArithmeticProofFramework ArithmeticProofFramework.ArakelovDegree ArithmeticProofFramework.ArithmeticGaussianGeometry
  RadialMetricAction

namespace OwnAbc.S07R2Select.Base

/-! ### Numerics (ours, Mathlib only plus the definitions `lamBinEntropy`, `powLeAdd`) -/

theorem lamBinEntropy_mono : Monotone lamBinEntropy := fun m n h => by
  unfold lamBinEntropy
  rcases m.eq_zero_or_pos with rfl | hm
  · simp only [Nat.cast_zero, zero_mul]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  · have h' : (m : ℝ) ≤ n := Nat.cast_le.2 h
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_le_mul h' (Real.log_le_log (by positivity) (by linarith)) (Real.log_nonneg (by linarith))
      (by linarith)

/-- Row bound numerics (release `FromColsCardSumTheory.logBound_9`). -/
theorem row_numerics_160 (R : ℕ) :
    (2 * R : ℕ) * (4 * lamBinEntropy (2 * (2 * R) + 1)) ≤ 160 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) := Real.log_le_log (by positivity) (by nlinarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
  have h₃ : lamBinEntropy (2 * (2 * R) + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    have : ((2 * (2 * R) + 1 : ℕ) : ℝ) = 4 * R + 1 := by push_cast; ring
    rw [lamBinEntropy, this]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

/-- Star numerics (release `IsCoprimePadicValIntTheory.logBound_9`). -/
theorem star_numerics_200 (R : ℕ) :
    (2 * R : ℕ) * (5 * lamBinEntropy (4 * R + 1)) ≤ 200 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) := Real.log_le_log (by positivity) (by nlinarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : lamBinEntropy (4 * R + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    rw [lamBinEntropy, show ((4 * R + 1 : ℕ) : ℝ) = 4 * R + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

/-- LogDeg numerics, `90 = 6 + 3·28` (release `RedDisjointEmptyLeftTheory.logBound_9`). -/
theorem logDeg_numerics_90 {e R H m : ℕ} (he : e ≤ 3 * m) (hR : R ≤ m) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    RedDisjointEmptyLeftTheory.powLeAdd e (2 * R) ((2 * H) ^ (e - 1)) ≤ 90 * m ^ 2 * Real.log (2 * H * m) := by
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hH' : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have hfac : (2 * m : ℝ) ≤ 2 * H * m := by nlinarith
  have hl0 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hl1 : Real.log (2 * H) ≤ Real.log (2 * H * m) := Real.log_le_log (by positivity) (by nlinarith)
  have hl2 : Real.log (2 * (7 * m : ℕ)) ≤ 4 * Real.log (2 * H * m) := by
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) (le_trans ?_ (pow_le_pow_left₀ (by positivity) hfac 4))
    rw [mul_pow]
    push_cast
    nlinarith [le_self_pow₀ hm' (show (4 : ℕ) ≠ 0 by norm_num)]
  have count : ((2 * R : ℕ) * (e - 1 : ℕ) : ℝ) ≤ 6 * m ^ 2 := by
    have : 2 * R * (e - 1) ≤ 2 * m * (3 * m) := Nat.mul_le_mul (by omega) (by omega)
    exact (by exact_mod_cast this : ((2 * R : ℕ) * (e - 1 : ℕ) : ℝ) ≤ 2 * m * (3 * m)).trans_eq (by ring)
  have first := mul_le_mul count hl1 hl0 (by positivity)
  have second : lamBinEntropy (e + 2 * (2 * R)) ≤ 28 * m ^ 2 * Real.log (2 * H * m) := by
    refine (lamBinEntropy_mono (show e + 2 * (2 * R) ≤ 7 * m by omega)).trans ?_
    have h₁ := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg (7 * m))
    have h₂ := mul_le_mul_of_nonneg_right (le_self_pow₀ hm' two_ne_zero) (hl0.trans hl1)
    rw [lamBinEntropy]
    push_cast at h₁ ⊢
    linarith
  rw [RedDisjointEmptyLeftTheory.powLeAdd, Real.log_pow, ← mul_assoc]
  linarith

theorem logC_mono {C C' : ℝ} (h : C ≤ C') (H m : ℕ) :
    C * m ^ 2 * Real.log (2 * H * m) ≤ C' * m ^ 2 * Real.log (2 * H * m) := by
  have log : 0 ≤ Real.log (2 * H * m) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * m)
  gcongr

/-! ### LogDeg and the field `goodReduction` from `logLeDeg` (ours) -/

section LogDeg
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)

/-- The inequality `logLeDeg` at constant `C₀` (the input). -/
def LogLeDegAt (C₀ : ℝ) : Prop :=
  ∀ {k : ℕ} (E : SupportMonomialDataMatrixDegData A k), 1 ≤ E.sumR → ∀ {e : ℕ}, e ≤ 2 * E.sumR + 1 →
    ∀ s : Finset Nat.Primes,
      ∑ v, -d.D (E.z v) + ∑ P ∈ s, A.localImageDefect P (RedDisjointEmptyLeftTheory.generalTypeAdjoin E e)
          (RedDisjointEmptyLeftTheory.numMemSpan E e) * Real.log P -
        C₀ * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) ≤ d.deg (E.sections e)

/-- The prime error is the local image defect (input; release `subBound_10`). -/
def ImageDefectBoundsJump : Prop :=
  ∀ {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) {P : Nat.Primes} {E' : BinaryForms.Data (A.res P).M k},
    E.ResCondition P E' → ∀ e : ℕ,
      FiniteMassSubmoduleSystem.rank (E'.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e) ≤
        A.localImageDefect P (RedDisjointEmptyLeftTheory.generalTypeAdjoin E e) (RedDisjointEmptyLeftTheory.numMemSpan E e)

/-- **LogDeg, ours** (release `eNNRealToRealNonneg`). -/
theorem logDeg_of {C₀ C : ℝ} (hC : C₀ ≤ C) (hLD : LogLeDegAt d C₀) (hsub : ImageDefectBoundsJump (A := A))
    (hnonpos : ∀ {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) (e : ℕ), d.deg (E.sections e) ≤ 0) :
    d.LogDegCondition C := by
  intro k E e he hR
  refine ⟨?_, fun P => A.localImageDefect P (RedDisjointEmptyLeftTheory.generalTypeAdjoin E e)
      (RedDisjointEmptyLeftTheory.numMemSpan E e), fun _ => ENNReal.toReal_nonneg, fun s => ?_,
    fun P E' h => hsub E h e⟩
  · have law := hLD E hR he ∅
    rw [Finset.sum_empty, add_zero] at law
    linarith [logC_mono hC E.H E.sumR]
  · have law := hLD E hR he s
    rw [Finset.sum_neg_distrib] at law
    linarith [hnonpos E e, logC_mono hC E.H E.sumR]

/-- **Field `goodReduction` (E6), ours** (release `hpSumLeSum`). -/
theorem goodReduction_of {C₀ C : ℝ} (hC : C₀ ≤ C) (hLD : LogLeDegAt d C₀)
    (hnonpos : ∀ {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) (e : ℕ), d.deg (E.sections e) ≤ 0)
    (hnn : ∀ {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) (P : Nat.Primes),
      0 ≤ RedDisjointEmptyLeftTheory.evalInProof_2 E P)
    (hlevel : ∀ {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) (P : Nat.Primes),
      RedDisjointEmptyLeftTheory.evalInProof_2 E P ≤ ∑ j ∈ Finset.range (2 * E.sumR),
        A.localImageDefect P (RedDisjointEmptyLeftTheory.generalTypeAdjoin E (j + 1))
          (RedDisjointEmptyLeftTheory.numMemSpan E (j + 1)))
    (hloc : ∀ {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) (P : Nat.Primes) (E' : BinaryForms.Data (A.res P).M k),
      E.ResCondition P E' →
      (∀ (p : ℚ × ℚ) (p' : AlgebraicClosureZMod P × AlgebraicClosureZMod P), p ≠ 0 → p' ≠ 0 →
        radius ((E'.h (A.res P).mass).fiber p') ^ 2 = radius ((E.h A.mass).fiber p) ^ 2 +
          2 * RedDisjointEmptyLeftTheory.evalInProof_2 E P) ∧
      ∀ p : ℤ × ℤ, E'.subalgebraMvPolynomial (p.1, p.2) →
        dist (A.reduceFiltration P (E.ringHomBound (atTopElim p))) (E'.ringHomBound (p.1, p.2)) ^ 2 ≤
          4 * E.sumR * RedDisjointEmptyLeftTheory.evalInProof_2 E P) :
    d.EvalPrimesCondition C := by
  intro k E
  -- the per-level budget (release `logBound_49`)
  have level : ∀ {e : ℕ}, 1 ≤ E.sumR → e ≤ 2 * E.sumR + 1 → ∀ s : Finset Nat.Primes,
      ∑ P ∈ s, A.localImageDefect P (RedDisjointEmptyLeftTheory.generalTypeAdjoin E e)
        (RedDisjointEmptyLeftTheory.numMemSpan E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) := by
    intro e hR he s
    have law := hLD E hR he s
    rw [Finset.sum_neg_distrib] at law
    linarith [hnonpos E e, logC_mono hC E.H E.sumR]
  refine ⟨RedDisjointEmptyLeftTheory.evalInProof_2 E, hnn E, fun s => ?_, fun P E' h => hloc E P E' h⟩
  have sum := Finset.sum_le_sum fun P (_ : P ∈ s) =>
    mul_le_mul_of_nonneg_right (hlevel E P) (Real.log_natCast_nonneg P)
  simp only [Finset.sum_mul] at sum
  rw [Finset.sum_comm] at sum
  refine sum.trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj => level ?_ ?_ s).trans_eq ?_)
  · have := Finset.mem_range.1 hj
    omega
  · have := Finset.mem_range.1 hj
    omega
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]

end LogDeg

/-! ### The row bound 160 (ours, from the one-step tower inequality) -/

section Row
open FromColsCardSumTheory
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)

/-- One more level of the tower costs `rank · log|x| + 4 lamBinEntropy` (input; release `towerBoundInProof_12`,
from the degree axioms via `fromColsLeLog_2`). -/
def TowerStep : Prop :=
  ∀ (U : ℕ → A.M.Sub Unit) (r : ℕ → ℚ) (x : ℚ), (∀ i, A.IsStepGenerated (U i)) → Antitone U →
    (∀ i, r (i + 1) = x * r i) → 1 ≤ |x| → ∀ n : ℕ,
      d.rationalMapDegreeDefect (towerImpl U (n + 1)) (row r (n + 1)) ≤
        d.rationalMapDegreeDefect (towerImpl U n) (row r n) +
          FiniteMassSubmoduleSystem.rank (U (n + 1)) * Real.log |(x : ℝ)| + 4 * lamBinEntropy (2 * (n + 1) + 1)

/-- The tower bound by induction (ours; release `towerLeLog`). -/
theorem towerLeLog_of (hstep : TowerStep d)
    (hbase : ∀ (U : ℕ → A.M.Sub Unit) (r : ℕ → ℚ), A.IsStepGenerated (U 0) → r 0 ≠ 0 →
      d.rationalMapDegreeDefect (towerImpl U 0) (row r 0) =
        FiniteMassSubmoduleSystem.rank (U 0) * Real.log |(r 0 : ℝ)|)
    {U : ℕ → A.M.Sub Unit} {r : ℕ → ℚ} {x : ℚ}
    (hU : ∀ i, A.IsStepGenerated (U i)) (anti : Antitone U) (hr₀ : r 0 ≠ 0) (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) :
    d.rationalMapDegreeDefect (towerImpl U n) (row r n) ≤
      FiniteMassSubmoduleSystem.rank (U 0) * Real.log |(r 0 : ℝ)| +
      (∑ i ∈ Finset.range n, FiniteMassSubmoduleSystem.rank (U (i + 1))) * Real.log |(x : ℝ)| +
        n * (4 * lamBinEntropy (2 * n + 1)) := by
  induction n with
  | zero => simp [hbase U r (hU 0) hr₀]
  | succ n ih =>
    have step := hstep U r x hU anti hr hx n
    have mono := mul_le_mul_of_nonneg_left (lamBinEntropy_mono (show 2 * n + 1 ≤ 2 * (n + 1) + 1 by omega))
      n.cast_nonneg
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith

/-- **The row bound 160, ours** (release `FromColsCardSumTheory.oneLeLog_4`). -/
theorem rowBound_of (hstep : TowerStep d)
    (hbase : ∀ (U : ℕ → A.M.Sub Unit) (r : ℕ → ℚ), A.IsStepGenerated (U 0) → r 0 ≠ 0 →
      d.rationalMapDegreeDefect (towerImpl U 0) (row r 0) =
        FiniteMassSubmoduleSystem.rank (U 0) * Real.log |(r 0 : ℝ)|)
    (hrange : ∀ {z : A.M.F} {R : ℕ}, BinaryForms.IsIntegerStepWithin z R →
      ∑ i ∈ Finset.range (2 * R), FiniteMassSubmoduleSystem.rank (z.step (((i + 1 : ℕ) : ℝ) - R)) =
        R + z.firstMoment)
    {x : ℚ} {z : A.M.F} {R : ℕ} (hfin : A.IsFiniteStepGenerated z) (hz : BinaryForms.IsIntegerStepWithin z R)
    (hx : 1 ≤ |x|) :
    d.rationalMapDegreeDefect (subInProof_37 z R) (matrixInProof_110 x R) ≤
      z.firstMoment * Real.log |(x : ℝ)| + 160 * R ^ 2 * Real.log (2 * R) := by
  have hx₀ : x ≠ 0 := by rintro rfl; norm_num at hx
  have := towerLeLog_of d hstep hbase (U := fun i => z.step ((i : ℝ) - R)) (r := fun i => x ^ ((i : ℤ) - R))
    (fun _ => hfin.2 _) (fun i j h => z.anti (sub_le_sub_right (Nat.cast_le.2 h) _)) (zpow_ne_zero _ hx₀)
    (fun i => by rw [Nat.cast_succ, add_sub_right_comm, zpow_add_one₀ hx₀, mul_comm]) hx (2 * R)
  have mass : FiniteMassSubmoduleSystem.rank (⊤ : A.M.Sub Unit) = 1 := A.mass
  have num := row_numerics_160 R
  simp only [Nat.cast_zero, zero_sub, hz.2.1, mass, hrange hz, Rat.cast_zpow, abs_zpow, Real.log_zpow,
    Int.cast_neg, Int.cast_natCast] at this
  change d.rationalMapDegreeDefect (subInProof_37 z R) (matrixInProof_110 x R) ≤ _ at this
  linarith

end Row

/-! ### The field `box` at 96 = 24 · 4 (ours, from the box lemma and Theorem 6.B) -/

section Box
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)

/-- The box lemma (input; release `stepBoundInProof_10`), for the function `χ = deg`, weights `log ℓ`, join cost 4. -/
def BoxLemmaForDeg : Prop :=
  ∀ {y z : A.M.F} {δ R : ℝ}, 0 < δ → δ ≤ R → A.IsFiniteStepGenerated y → A.IsFiniteStepGenerated z →
    StepLogCondition y δ R → StepLogCondition z δ R →
    (∀ S S' : A.M.Sub Unit, A.IsStepGenerated S → A.IsStepGenerated S' →
      d.deg S + d.deg S' + ∑' ℓ : Nat.Primes, Real.log (ℓ : ℕ) * A.localJoinDefect ℓ S S' - 4 ≤
        d.deg (S ⊔ S') + d.deg (S ⊓ S')) →
    (∫ a : ℝ, d.deg (y.step a)) + (∫ a : ℝ, d.deg (z.step a)) +
        ∑' ℓ : Nat.Primes, Real.log (ℓ : ℕ) * A.scalarColumnImage ℓ y z - 24 * R * Real.log (2 * R / δ) * 4 ≤
      ∫ a : ℝ, d.deg ((y ⊞₂ z).step a)

/-- **Field `box` at `C ≥ 96`, ours** (release `degLog_3`). -/
theorem box_of {C : ℝ} (hC : 96 ≤ C) (hbox : BoxLemmaForDeg d)
    (h6B : ∀ (S S' : A.M.Sub Unit), A.IsStepGenerated S → A.IsStepGenerated S' →
      d.deg S + d.deg S' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ S S' - 4 ≤
        d.deg (S ⊔ S') + d.deg (S ⊓ S')) :
    d.LogPrimesLogCondition C := by
  intro y z δ R hδ hR hy0 hz0 hy hz
  have h := hbox hδ hR hy0 hz0 hy hz h6B
  have pos : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg ((one_le_div hδ).2 (by linarith)))
  have := mul_le_mul_of_nonneg_right hC pos
  simp only [primesLog, D]
  linarith

end Box

/-! ### The star estimate at 200 (ours, from the per-level inequality and four identities) -/

section Star
open IsCoprimePadicValIntTheory ArithmeticGaussianGeometry BinaryForms
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {k : ℕ} (E : SupportMonomialDataMatrixDegData A k)
  {p : ℤ × ℤ} (ν : CharZeroInjectiveCondition A) {𝔓 : Fin k → Finset Nat.Primes}

/-- **The star estimate at 200, ours** (release `IsCoprimePadicValIntTheory.infinitePlaceLeLogHeight`).
Inputs: (S1) the per-level inequality `coeffLeCard` (cost `2 lamBinEntropy` per level), and the identities
(S2) the `ℓ`-adic sum over levels, (S3) the height identity, (S4) `degSupp ⊥ = 0` at level 0,
(S5) `rangeEqPow` (rank sum = `radius² − R²`), (S6) `rangeEqAdd` (first moment). -/
theorem star_of (V : ℕ → ℝ)
    (hV : ∀ j < 2 * E.sumR, d.integralMapDegreeDefect (E.sections (j + 1)) (monomialRow p (j + 1)) ≤
      j * ht p * FiniteMassSubmoduleSystem.rank ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) + V j +
        3 * lamBinEntropy (4 * E.sumR + 1))
    (hS1 : ∀ j : ℕ,
      d.degSupp ν (E.sections (j + 1)) - d.degSupp ν (E.sections j) + FiniteMassSubmoduleSystem.rank (E.sections j) * ht p -
          2 * lamBinEntropy (2 * j + 1) +
        (∑ v, (E.R v - (E.z v).firstMoment) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
          FiniteMassSubmoduleSystem.rank ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) -
        ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.grpOverPrimes ℓ ((E.ringHomBound (atTopElim p)).step (E.sumR - j))
          ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) -
        d.integralMapDegreeDefect (E.sections (j + 1)) (monomialRow p (j + 1)) ≤
          d.degSupp ν ((E.ringHomBound (atTopElim p)).step (E.sumR - j)))
    (hS2 : ∑ j ∈ Finset.range (2 * E.sumR), (∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ *
        A.grpOverPrimes ℓ ((E.ringHomBound (atTopElim p)).step (E.sumR - j))
          ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v))) =
      ∑ v, ∑ ℓ ∈ 𝔓 v, A.logPadicValInt ℓ (E.u v p) (E.ringHomBound (atTopElim p)) (E.z v))
    (hS3 : ∑ j ∈ Finset.range (2 * E.sumR), d.degSupp ν ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) =
      -d.suppLog ν (E.ringHomBound (atTopElim p)))
    (hS4 : d.degSupp ν (E.sections 0) = 0)
    (hS5 : ∑ j ∈ Finset.range (2 * E.sumR), (FiniteMassSubmoduleSystem.rank (E.sections j) -
        j * FiniteMassSubmoduleSystem.rank ((E.ringHomBound (atTopElim p)).step (E.sumR - j))) =
      radius (E.ringHomBound (atTopElim p)) ^ 2 - E.sumR ^ 2)
    (hS6 : ∑ j ∈ Finset.range (2 * E.sumR), FiniteMassSubmoduleSystem.rank ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) =
      E.sumR + (E.ringHomBound (atTopElim p)).firstMoment) :
    d.degSupp ν (E.sections (2 * E.sumR)) + ht p * (radius (E.ringHomBound (atTopElim p)) ^ 2 - E.sumR ^ 2) +
      (E.sumR + (E.ringHomBound (atTopElim p)).firstMoment) * ∑ v, (E.R v - (E.z v).firstMoment) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ -
      200 * E.sumR ^ 2 * Real.log (2 * E.sumR) ≤
    ∑ v, ∑ ℓ ∈ 𝔓 v, A.logPadicValInt ℓ (E.u v p) (E.ringHomBound (atTopElim p)) (E.z v) + ∑ j ∈ Finset.range (2 * E.sumR), V j -
      d.suppLog ν (E.ringHomBound (atTopElim p)) := by
  set y := E.ringHomBound (atTopElim p)
  set L := ∑ v, (E.R v - (E.z v).firstMoment) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ
  set b := fun j : ℕ => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.grpOverPrimes ℓ (y.step (E.sumR - j))
    ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) with hb
  -- per level: (S1) + hV + monotonicity of the entropy term; total cost 5·lamBinEntropy(4R+1) per level
  have steps : ∑ j ∈ Finset.range (2 * E.sumR), ((d.degSupp ν (E.sections (j + 1)) - d.degSupp ν (E.sections j)) +
      ht p * (FiniteMassSubmoduleSystem.rank (E.sections j) - j * FiniteMassSubmoduleSystem.rank (y.step (E.sumR - j))) +
        FiniteMassSubmoduleSystem.rank (y.step (E.sumR - j)) * L - 5 * lamBinEntropy (4 * E.sumR + 1)) ≤
      ∑ j ∈ Finset.range (2 * E.sumR), (b j + V j + d.degSupp ν (y.step (E.sumR - j))) :=
    Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      linarith [hS1 j, hV j hj, lamBinEntropy_mono (show 2 * j + 1 ≤ 4 * E.sumR + 1 by omega)]
  have hS2' : ∑ j ∈ Finset.range (2 * E.sumR), b j =
      ∑ v, ∑ ℓ ∈ 𝔓 v, A.logPadicValInt ℓ (E.u v p) y (E.z v) := hS2
  -- sum the levels: telescoping, then the identities
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib _ fun _ => 5 * lamBinEntropy _, ← Finset.mul_sum,
    ← Finset.sum_mul] at steps
  rw [Finset.sum_range_sub fun j => d.degSupp ν (E.sections j), hS4, hS5, hS6, hS2', hS3, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at steps
  linarith [star_numerics_200 E.sumR]

/-- Consistency: the release's lemmas discharge (S1)–(S6). -/
theorem star_imported (hc : IsCoprime p.1 p.2) (hp : E.subalgebraMvPolynomial (atTopElim p))
    (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (V : ℕ → ℝ)
    (hV : ∀ j < 2 * E.sumR, d.integralMapDegreeDefect (E.sections (j + 1)) (monomialRow p (j + 1)) ≤
      j * ht p * FiniteMassSubmoduleSystem.rank ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) + V j +
        3 * lamBinEntropy (4 * E.sumR + 1)) :
    d.degSupp ν (E.sections (2 * E.sumR)) + ht p * (radius (E.ringHomBound (atTopElim p)) ^ 2 - E.sumR ^ 2) +
      (E.sumR + (E.ringHomBound (atTopElim p)).firstMoment) * ∑ v, (E.R v - (E.z v).firstMoment) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ -
      200 * E.sumR ^ 2 * Real.log (2 * E.sumR) ≤
    ∑ v, ∑ ℓ ∈ 𝔓 v, A.logPadicValInt ℓ (E.u v p) (E.ringHomBound (atTopElim p)) (E.z v) + ∑ j ∈ Finset.range (2 * E.sumR), V j -
      d.suppLog ν (E.ringHomBound (atTopElim p)) := by
  have int := onePointInfty E hp
  refine star_of d E ν V hV (fun j => coeffLeCard d E ν hc hp hd hν j) ?_ ?_ ?_ (rangeEqPow E hp) (rangeEqAdd int)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [logPadicValInt, iocIdentity_3 ℓ int _ ((A.pl ℓ).integralIdentityIdentity _ 0).2.1, ← Finset.mul_sum,
      iocEqRange_2 _ fun a => A.grpOverPrimes ℓ ((E.ringHomBound (atTopElim p)).step a) _]
  · rw [d.iocIdentity_2 ν (imageSubset _ E.fin _) int, neg_neg,
      iocEqRange_2 _ fun a => d.degSupp ν ((E.ringHomBound (atTopElim p)).step a)]
  · rw [SubmoduleSystem.Sub.sIdentity_2 (E.sections 0) ⊥, d.subEqZero_9]

end Star

/-! ### Consistency: the release's lemmas discharge every hypothesis -/

theorem logDeg_imported {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {C : ℝ} (hC : 90 ≤ C) :
    d.LogDegCondition C :=
  logDeg_of d hC (fun E hR _ he s => RedDisjointEmptyLeftTheory.logLeDeg E d hR he s)
    (fun E _ _ h e => RedDisjointEmptyLeftTheory.subBound_10 E d h e)
    (fun E e => d.nonpos _ (ArithmeticGaussianGeometry.finInProof E.toData E.fin e))

theorem goodReduction_imported {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {C : ℝ} (hC : 90 ≤ C) :
    d.EvalPrimesCondition C :=
  goodReduction_of d hC (fun E hR _ he s => RedDisjointEmptyLeftTheory.logLeDeg E d hR he s)
    (fun E e => d.nonpos _ (ArithmeticGaussianGeometry.finInProof E.toData E.fin e))
    (fun E P => RedDisjointEmptyLeftTheory.evalNonnegInProof E P)
    (fun E P => RedDisjointEmptyLeftTheory.evalLeRange E d P)
    (fun E P E' h => ⟨fun p p' hp hp' => RedDisjointEmptyLeftTheory.powEqEval E h hp hp',
      fun p hp => RedDisjointEmptyLeftTheory.distIdentity_31 E h hp⟩)

theorem rowBound_imported {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {x : ℚ} {z : A.M.F} {R : ℕ}
    (hfin : A.IsFiniteStepGenerated z) (hz : BinaryForms.IsIntegerStepWithin z R) (hx : 1 ≤ |x|) :
    d.rationalMapDegreeDefect (subInProof_37 z R) (matrixInProof_110 x R) ≤
      z.firstMoment * Real.log |(x : ℝ)| + 160 * R ^ 2 * Real.log (2 * R) :=
  rowBound_of d (fun U r x hU anti hr hx n => FromColsCardSumTheory.towerBoundInProof_12 d hU anti hr hx n)
    (fun U r hU hr => FromColsCardSumTheory.towerEqLog d hU hr)
    (fun hz => FromColsCardSumTheory.rangeEqAdd hz) hfin hz hx

theorem box_imported {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {C : ℝ} (hC : 96 ≤ C) :
    d.LogPrimesLogCondition C :=
  box_of d hC (fun hδ hR hy0 hz0 hy hz h6B => d.stepBoundInProof_10 hδ hR hy0 hz0 hy hz d.deg d.degEqZero
      d.degEqZero_2 (fun ℓ => Real.log ℓ) 1
      (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num) h6B)
    (fun S S' hS hS' => by simpa using d.degBoundInProof hS hS')

end OwnAbc.S07R2Select.Base


/-! ## Audit (same definitions as `OwnAbc/S07Degree`; `#audit_proof` = repository theorems beyond the statement's
vocabulary) -/

open Lean Meta Elab Command in
def OwnAbc.S07R2Select.Base.repoThms (env : Environment) (c : Name) : NameSet := Id.run do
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
def OwnAbc.S07R2Select.Base.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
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
elab "#audit_proof_Base " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R2Select.Base.repoThms env c
    let sb := OwnAbc.S07R2Select.Base.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 25}"

#audit_ours OwnAbc.S07R2Select.Base.lamBinEntropy_mono
#audit_ours OwnAbc.S07R2Select.Base.row_numerics_160
#audit_ours OwnAbc.S07R2Select.Base.star_numerics_200
#audit_ours OwnAbc.S07R2Select.Base.logDeg_numerics_90
#audit_ours OwnAbc.S07R2Select.Base.logC_mono
#audit_proof_Base OwnAbc.S07R2Select.Base.star_of OwnAbc.S07R2Select.Base.star_imported ArithmeticProofFramework.IsCoprimePadicValIntTheory.rangeEqPow
#audit_proof_Base OwnAbc.S07R2Select.Base.logDeg_of OwnAbc.S07R2Select.Base.goodReduction_of OwnAbc.S07R2Select.Base.towerLeLog_of OwnAbc.S07R2Select.Base.rowBound_of OwnAbc.S07R2Select.Base.box_of OwnAbc.S07R2Select.Base.logDeg_imported OwnAbc.S07R2Select.Base.goodReduction_imported OwnAbc.S07R2Select.Base.rowBound_imported OwnAbc.S07R2Select.Base.box_imported
-- (release sizes measured in base-run1.txt) #audit_proof_Base ArithmeticProofFramework.RedDisjointEmptyLeftTheory.logLeDeg ArithmeticProofFramework.RedDisjointEmptyLeftTheory.evalDistinctLeComapSubmodule ArithmeticProofFramework.RedDisjointEmptyLeftTheory.subBound_10 ArithmeticProofFramework.RedDisjointEmptyLeftTheory.evalLeRange ArithmeticProofFramework.RedDisjointEmptyLeftTheory.powEqEval ArithmeticProofFramework.RedDisjointEmptyLeftTheory.distIdentity_31 ArithmeticProofFramework.FromColsCardSumTheory.towerBoundInProof_12 ArithmeticProofFramework.FromColsCardSumTheory.fromColsLeLog_2 ArithmeticProofFramework.FromColsCardSumTheory.towerEqLog ArithmeticProofFramework.FromColsCardSumTheory.rangeEqAdd ArithmeticProofFramework.FromColsCardSumTheory.oneLeLog_4 ArithmeticProofFramework.ArakelovDegree.stepBoundInProof_10 ArithmeticProofFramework.ArakelovDegree.toRingHomEqFinrank ArithmeticProofFramework.ArakelovDegree.degBoundInProof ArithmeticProofFramework.IsCoprimePadicValIntTheory.infinitePlaceLeLogHeight ArithmeticProofFramework.IsCoprimePadicValIntTheory.coeffLeCard ArithmeticProofFramework.IsCoprimePadicValIntTheory.integralIdentityLeStep
-- (release sizes measured in base-run1.txt) #audit_proof_Base ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.eNNRealToRealNonneg ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.hpSumLeSum ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.degLog_3 ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.lowGam ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.dataShare ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.finInProof_7 ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.mulLeMulOfNonnegRightMulNonneg
#print axioms OwnAbc.S07R2Select.Base.logDeg_of
#print axioms OwnAbc.S07R2Select.Base.goodReduction_of
#print axioms OwnAbc.S07R2Select.Base.rowBound_of
#print axioms OwnAbc.S07R2Select.Base.box_of
#print axioms OwnAbc.S07R2Select.Base.star_of
