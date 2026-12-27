import OwnAbc.Audit
import AbsoluteShtuka.Proof.PrimeSelection

/-!
# Step 7, part C (ii): the selection skeleton, re-done by us

Release: `goodPrimeSelection_of_geometry A = arithmeticCondition_19_of A scaleChoice rootPrimeData_of_lifts`,
which is `maxIdentity_39_of` (`src/AbsoluteShtuka/AbcFromShtuka.lean`) at `Q₀ = geometryRule n m`, which ends in
`preTol = maxIdentity_55 ∘ filterVarArithmetic` (`TowerConstants/SubmoduleRelativeInequalityAt.lean`).

**Plain math of the skeleton** (ours, numbered as in the Lean below).

Given: a rule system `T` in the order-reduction regime at size `m` (so `1 ≤ n ≤ k ≤ m`), the rule bounds `hl`, and
a scale `J ≥ geometryRule n m = ((100 m³)²⁰⁰ · 3^(100 n²))^K`, `K = 530·b`, `b = 84 n + 94 + max(n, 10, 2000)`.

1. (`hyp_facts`) `n ≤ m`, `0 < n`, and with `Q = 100 m³`: `100 ≤ Q`, `n ≤ Q`.
2. Pick a degree `d` on `A` (existence, imported) and its bound at 2000 (part C (i)).
3. (scale, imported §9) Apply the scale choice with `Q^200`: a `t` with `Q^200 ≤ t`, `t^K ≤ J`, `5(2 log J + 4)^n ≤ √t`.
4. (`big_t`) `10⁶ (M + 1)³ ≤ Q^200 ≤ t`, `M = max(n, 10, 2000)`, since `M + 1 ≤ Q²` and `10⁶ ≤ Q³`.
5. (`logJ_le_t`) `log J ≤ 2 log J + 4 ≤ (2 log J + 4)^n ≤ √t ≤ t`.
6. (`scaleData`) the scale package `LogBoundLogScaleData`: `20 ≤ J`, `20 ≤ b`, `K ≤ t` (as `K ≤ K log t = log t^K ≤ log J ≤ t`),
   `11 n + 20 ≤ t`, `2000 ≤ t²`, `t^K ≤ J`, `t^(10(b + 30)) ≤ J`.
7. (`windowSizes`) the window sizes `𝔖 = {t²} ∪ {J/Q¹² + 2t² + i·J/Q¹³ : i ≤ Q¹³ + 1}` lie in `[t², 2J]` (because
   `8t² ≤ t³ ≤ J`) and `100 n |𝔖| ≤ 400 Q¹⁴ ≤ Q⁶⁰⁰ ≤ t³`.
8. (lifts, imported, part A) root-prime data `S` with sizes `𝔖` (`LogCardCondition_4`).
9. (`preTol`, imported, one layer down in `preTol_of`) choose `q`, then `p`, and transfer: `PrimeNeZeroCondition_39`.
10. (`tol`) `(100 m³)¹² ≤ geometryRule n m`, and `0 ≤ J`.

`preTol_of` (ours) is the next layer: with `𝒲` the rule formulas, (a) every formula in `𝒲` has bounded atoms and
`Σ size ≤ 35 m³` (`forAllDataLeRules`, imported), (b) a good `q` and then a good `p` at which every formula's rank
moves by at most `size · ε` (`filterVarArithmetic`, imported: the window count, Markov, union bound, formula
induction and frame lemma live here), (c) the transfer of the rules-sum inequality to `p` (`maxIdentity_55`,
imported: `sumLeRel`, `relLeAdd_2`, i.e. the Liouville/lift side).
-/

open Arithmetic Arithmetic.AbcPolynomialMethod Arithmetic.E Arithmetic.E.WidthExponentTheory ArithmeticProofFramework

namespace OwnAbc.S07Degree

/-- Step 1 (ours). -/
theorem hyp_facts {T : FinDecDepRulesData} {s : PrimePowerModules.UltrafilterTendstoAtTopRepData} {m : ℕ}
    (hyp : AtomRulesTheory.OrderReductionHypotheses T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have h1 : T.n ≤ T.k := hyp.wf.card.2.1
  have h2 : 0 < T.k := hyp.wf.card.2.2
  have h3 : T.k ≤ m := hyp.k
  obtain ⟨l⟩ := hyp.wf.ne
  have h4 := hyp.wf.dep l
  have hm : 1 ≤ m := by omega
  have hm3 : m ≤ m ^ 3 := by
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ 3 := Nat.pow_le_pow_right hm (by norm_num)
  have hm3' : 1 ≤ m ^ 3 := le_trans hm hm3
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Step 5 (ours). -/
theorem logJ_le_t {n K : ℕ} {J t : ℝ} (hn : 0 < n) (ht : 1 ≤ t) (hJ : t ^ K ≤ J)
    (depth : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : Real.log J ≤ t := by
  have hJ1 : 1 ≤ J := le_trans (one_le_pow₀ ht) hJ
  have hlog : 0 ≤ Real.log J := Real.log_nonneg hJ1
  have hx : 1 ≤ 2 * Real.log J + 4 := by linarith
  have hpow : 2 * Real.log J + 4 ≤ (2 * Real.log J + 4) ^ n := by
    calc 2 * Real.log J + 4 = (2 * Real.log J + 4) ^ 1 := (pow_one _).symm
      _ ≤ (2 * Real.log J + 4) ^ n := pow_le_pow_right₀ hx hn
  have hsq : √t ≤ t := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  linarith

/-- Step 6 (ours): the scale package. -/
theorem scaleData {n : ℕ} {J t : ℝ}
    (hT : 10 ^ 6 * ((ExplicitBounds.maxInProof_18 2000 n : ℝ) + 1) ^ 3 ≤ t)
    (hJ : t ^ (maxInProof_5 n * 530) ≤ J) (hlog : Real.log J ≤ t) :
    ExplicitBounds.LogBoundLogScaleData n (maxInProof_5 n) (maxInProof_5 n * 530) 2000 J t := by
  set M : ℕ := ExplicitBounds.maxInProof_18 2000 n with hMdef
  have hnM : n ≤ M := le_trans (le_max_left n 10) (le_max_left _ _)
  have hb : 94 ≤ maxInProof_5 n := by unfold maxInProof_5; omega
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hcube : (M : ℝ) + 1 ≤ ((M : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have ht6 : (10 : ℝ) ^ 6 * ((M : ℝ) + 1) ≤ t := le_trans (by nlinarith) hT
  have ht : (10 : ℝ) ^ 6 ≤ t := by nlinarith
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have hmono : ∀ k ≤ maxInProof_5 n * 530, t ^ k ≤ J := fun k hk =>
    le_trans (pow_le_pow_right₀ ht1 hk) hJ
  have htJ : t ≤ J := by simpa using hmono 1 (by omega)
  have hlogt : 1 ≤ Real.log t := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hK : ((maxInProof_5 n * 530 : ℕ) : ℝ) ≤ t := by
    have h1 : ((maxInProof_5 n * 530 : ℕ) : ℝ) ≤ (maxInProof_5 n * 530 : ℕ) * Real.log t :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hlogt
    have h2 : ((maxInProof_5 n * 530 : ℕ) : ℝ) * Real.log t = Real.log (t ^ (maxInProof_5 n * 530)) :=
      (Real.log_pow _ _).symm
    have h3 : Real.log (t ^ (maxInProof_5 n * 530)) ≤ Real.log J :=
      Real.log_le_log (by positivity) hJ
    linarith
  have hnR : (n : ℝ) ≤ M := by exact_mod_cast hnM
  refine ⟨hlog, by linarith, by omega, ⟨hK, by nlinarith, by nlinarith⟩, hJ, hmono _ (by omega)⟩

/-- Step 7 (ours): the window sizes. -/
theorem windowSizes {n b C Q : ℕ} {c₀ J t : ℝ} (hbig : ExplicitBounds.LogBoundLogScaleData n b C c₀ J t)
    (hQ : 100 ≤ Q) (hn : n ≤ Q) (ht : (Q : ℝ) ^ 200 ≤ t) :
    (∀ z ∈ ExplicitBounds.PrimeLevels.insertRange_7 J t Q, t ^ 2 ≤ z ∧ z ≤ 2 * J) ∧
      100 * (n : ℝ) * (ExplicitBounds.PrimeLevels.insertRange_7 J t Q).card ≤ t ^ 3 := by
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ1 : (1 : ℝ) ≤ Q := by linarith
  have hQt : (Q : ℝ) ≤ t := le_trans (le_self_pow₀ hQ1 (by norm_num)) ht
  have ht8 : (8 : ℝ) ≤ t := by linarith
  have ht3J : t ^ 3 ≤ J :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hbig.hPowLeJ_3
  have h8 : 8 * t ^ 2 ≤ J := by nlinarith
  have hJ0 : 0 ≤ J := by nlinarith
  have hQ12 : (100 : ℝ) ≤ (Q : ℝ) ^ 12 := le_trans hQ' (le_self_pow₀ hQ1 (by norm_num))
  have hQ13 : (100 : ℝ) ≤ (Q : ℝ) ^ 13 := le_trans hQ' (le_self_pow₀ hQ1 (by norm_num))
  have hQ13p : (0 : ℝ) < (Q : ℝ) ^ 13 := by positivity
  have e12 : J / (Q : ℝ) ^ 12 ≤ J / 100 := div_le_div_of_nonneg_left hJ0 (by norm_num) hQ12
  have e13 : J / (Q : ℝ) ^ 13 ≤ J / 100 := div_le_div_of_nonneg_left hJ0 (by norm_num) hQ13
  constructor
  · intro z hz
    simp only [ExplicitBounds.PrimeLevels.insertRange_7, Finset.mem_insert, Finset.mem_image,
      Finset.mem_range] at hz
    rcases hz with rfl | ⟨i, hi, rfl⟩
    · exact ⟨le_rfl, by nlinarith⟩
    · unfold ExplicitBounds.PrimeLevels.levelInProof_11
      have hi' : (i : ℝ) ≤ (Q : ℝ) ^ 13 + 1 := by
        have : i ≤ Q ^ 13 + 1 := by omega
        exact_mod_cast this
      have hstep : (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ J + J / (Q : ℝ) ^ 13 := by
        calc (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) :=
              mul_le_mul_of_nonneg_right hi' (by positivity)
          _ = J + J / (Q : ℝ) ^ 13 := by field_simp
      have h0 : 0 ≤ J / (Q : ℝ) ^ 12 := by positivity
      have h0' : 0 ≤ (i : ℝ) * (J / (Q : ℝ) ^ 13) := by positivity
      constructor <;> nlinarith
  · have hc : (ExplicitBounds.PrimeLevels.insertRange_7 J t Q).card ≤ Q ^ 13 + 3 := by
      unfold ExplicitBounds.PrimeLevels.insertRange_7
      refine le_trans (Finset.card_insert_le _ _) ?_
      have := Finset.card_image_le (s := Finset.range (Q ^ 13 + 2))
        (f := fun i : ℕ => ExplicitBounds.PrimeLevels.levelInProof_11 J t Q + i * (J / (Q : ℝ) ^ 13))
      rw [Finset.card_range] at this
      omega
    have hc' : ((ExplicitBounds.PrimeLevels.insertRange_7 J t Q).card : ℝ) ≤ 4 * (Q : ℝ) ^ 13 := by
      have : ((ExplicitBounds.PrimeLevels.insertRange_7 J t Q).card : ℝ) ≤ (Q : ℝ) ^ 13 + 3 := by
        exact_mod_cast hc
      linarith
    have hn' : (n : ℝ) ≤ Q := by exact_mod_cast hn
    have hQ16 : (Q : ℝ) ^ 16 ≤ t ^ 3 := by
      calc (Q : ℝ) ^ 16 ≤ (Q : ℝ) ^ 600 := pow_le_pow_right₀ hQ1 (by norm_num)
        _ = ((Q : ℝ) ^ 200) ^ 3 := by rw [← pow_mul]
        _ ≤ t ^ 3 := pow_le_pow_left₀ (by positivity) ht 3
    have h400 : 400 * (Q : ℝ) ^ 14 ≤ (Q : ℝ) ^ 16 := by
      have : (400 : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith
      calc 400 * (Q : ℝ) ^ 14 ≤ (Q : ℝ) ^ 2 * (Q : ℝ) ^ 14 :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = (Q : ℝ) ^ 16 := by ring
    calc 100 * (n : ℝ) * (ExplicitBounds.PrimeLevels.insertRange_7 J t Q).card
        ≤ 100 * (Q : ℝ) * (4 * (Q : ℝ) ^ 13) := by gcongr
      _ = 400 * (Q : ℝ) ^ 14 := by ring
      _ ≤ t ^ 3 := le_trans h400 hQ16

/-- Step 4 (ours): `10⁶ (max(n,10,2000) + 1)³ ≤ (100 m³)^200` once `n ≤ 100 m³`. -/
theorem big_t {n Q : ℕ} (hQ : 100 ≤ Q) (hn : n ≤ Q) :
    10 ^ 6 * (ExplicitBounds.maxInProof_18 2000 n + 1) ^ 3 ≤ Q ^ 200 := by
  have hM : ExplicitBounds.maxInProof_18 2000 n + 1 ≤ Q * Q := by
    have h1 : ExplicitBounds.maxInProof_18 2000 n ≤ n + 2000 := by
      unfold ExplicitBounds.maxInProof_18; omega
    have h2 : 100 * Q ≤ Q * Q := Nat.mul_le_mul_right Q hQ
    omega
  have h6 : 10 ^ 6 ≤ Q ^ 3 := by
    calc 10 ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ Q ^ 3 := Nat.pow_le_pow_left hQ 3
  calc 10 ^ 6 * (ExplicitBounds.maxInProof_18 2000 n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
        Nat.mul_le_mul h6 (Nat.pow_le_pow_left hM 3)
    _ = Q ^ 9 := by ring
    _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)

/-- Step 10 (ours): `(100 m³)¹² ≤ geometryRule n m`. -/
theorem tol_le {n m : ℕ} (hQ : 100 ≤ 100 * m ^ 3) : (100 * m ^ 3) ^ 12 ≤ arithmeticInProof_7 n m := by
  unfold arithmeticInProof_7
  have hK : 1 ≤ maxInProof_5 n * 530 := by unfold maxInProof_5; omega
  have h3 : 1 ≤ 3 ^ (100 * n ^ 2) := Nat.one_le_pow _ _ (by norm_num)
  calc (100 * m ^ 3) ^ 12 ≤ (100 * m ^ 3) ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ (100 * m ^ 3) ^ 200 * 3 ^ (100 * n ^ 2) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ _ := Nat.le_self_pow (by omega) _

/-- **The selection skeleton (ours).** `maxIdentity_39_of` + `arithmeticCondition_19_of`, re-done, with the
imported inputs as hypotheses: degree existence, the bound at 2000, the scale choice, the lift data, and the
`q`/`p`-choice-and-transfer step `preTol`. -/
theorem goodPrimeSelection_of_inputs (A : ArithmeticGaussianGeometry)
    (hDeg : Nonempty (ArakelovDegree A))
    (hBound : ∀ d : ArakelovDegree A, d.NumberFieldAlgebraMapCondition 2000)
    (scale : LogArithmeticCondition) (hL : LogCardCondition_4)
    (hPreTol : ∀ {T : FinDecDepRulesData} {maxIdentity : T.V → ℝ} {s : PrimePowerModules.UltrafilterTendstoAtTopRepData}
      {m Q : ℕ} {d : ArakelovDegree A} {S : ExplicitBounds.RootAckPrimesLogSizesData d T.n} {b C : ℕ} {J t : ℝ},
      ExplicitBounds.PrimeLevels.NumFactorialBoundRootAckLevelData S b C J t (100 * m ^ 3) →
      AtomRulesTheory.OrderReductionHypotheses T s m → (∀ r ∈ T.rules, 0 ≤ maxIdentity r.z ∧ maxIdentity r.z ≤ T.k) →
      0 ≤ J → (100 * m ^ 3) ^ 12 ≤ Q → PrimeNeZeroCondition_39 T maxIdentity s m Q J) :
    MaxIdentityOrderReductionCondition arithmeticInProof_7 := by
  intro T maxIdentity s m J hyp hl hJ
  obtain ⟨d⟩ := hDeg
  obtain ⟨-, n0, hQ, hnQ⟩ := hyp_facts hyp
  have hQ1 : (1 : ℝ) ≤ ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 100 * m ^ 3))
  have hJ' : (((100 * m ^ 3 : ℕ) : ℝ) ^ 200 * 3 ^ (100 * T.n ^ 2)) ^ (maxInProof_5 T.n * 530) ≤ J := by
    refine le_trans (le_of_eq ?_) hJ
    unfold arithmeticInProof_7
    push_cast
    ring
  obtain ⟨t, hQt, hK, depth⟩ := scale T.n _ J n0 hQ1 hJ'
  have hT : 10 ^ 6 * ((ExplicitBounds.maxInProof_18 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ hQt
    have := big_t hQ hnQ
    have h' : ((10 ^ 6 * (ExplicitBounds.maxInProof_18 2000 T.n + 1) ^ 3 : ℕ) : ℝ) ≤
        ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 := by
      rw [← Nat.cast_pow]; exact Nat.cast_le.2 this
    refine le_trans (le_of_eq ?_) h'
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    norm_num
  have ht1 : (1 : ℝ) ≤ t := le_trans hQ1 hQt
  have hdata := scaleData hT hK (logJ_le_t n0 ht1 hK depth)
  have hsz := windowSizes hdata hQ hnQ hQt
  obtain ⟨S, num, fb, sizes⟩ := hL d (hBound d) T.n J t _ n0 hT hK depth hsz.1 hsz.2
  have hJ0 : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) hJ
  exact hPreTol ⟨num, fb, hQ, n0, hnQ, hQt, sizes⟩ hyp hl hJ0 (tol_le hQ)

/-- **One layer down (ours): `preTol` from its three inputs.** -/
theorem preTol_of {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {T : FinDecDepRulesData}
    {maxIdentity : T.V → ℝ} {s : PrimePowerModules.UltrafilterTendstoAtTopRepData} {m Q : ℕ}
    {S : ExplicitBounds.RootAckPrimesLogSizesData d T.n} {b C : ℕ} {J t : ℝ}
    (forAll : AtomRulesTheory.OrderReductionHypotheses T s m → (∀ r ∈ T.rules, 0 ≤ maxIdentity r.z ∧ maxIdentity r.z ≤ T.k) →
      (∀ x ∈ submoduleRelativeInequalityAt T maxIdentity s,
        x.ForAllDataInProof (AtomRulesTheory.RelativeInequalityAt.SubringLamCondition T m) ∧
        PrimePowerModules.WittCellGeometry.subalgebraMvPolynomial_2 x ≤ 35 * m ^ 3) ∧
      ((submoduleRelativeInequalityAt T maxIdentity s).map PrimePowerModules.WittCellGeometry.subalgebraMvPolynomial_2).sum
        ≤ 35 * m ^ 3)
    (chooseQP : ExplicitBounds.PrimeLevels.NumFactorialBoundRootAckLevelData S b C J t (100 * m ^ 3) →
      AtomRulesTheory.OrderReductionHypotheses T s m → (100 * m ^ 3) ^ 12 ≤ Q →
      (∀ x ∈ submoduleRelativeInequalityAt T maxIdentity s,
        x.ForAllDataInProof (AtomRulesTheory.RelativeInequalityAt.SubringLamCondition T m)) →
      ((submoduleRelativeInequalityAt T maxIdentity s).map PrimePowerModules.WittCellGeometry.subalgebraMvPolynomial_2).sum
        ≤ 35 * m ^ 3 →
      ArithmeticPrimeCondition_3 T s m Q J (submoduleRelativeInequalityAt T maxIdentity s))
    (transfer : AtomRulesTheory.OrderReductionHypotheses T s m → (∀ r ∈ T.rules, 0 ≤ maxIdentity r.z ∧ maxIdentity r.z ≤ T.k) →
      0 ≤ J → ArithmeticPrimeCondition_3 T s m Q J (submoduleRelativeInequalityAt T maxIdentity s) →
      PrimeNeZeroCondition_39 T maxIdentity s m Q J)
    (pre : ExplicitBounds.PrimeLevels.NumFactorialBoundRootAckLevelData S b C J t (100 * m ^ 3))
    (hH : AtomRulesTheory.OrderReductionHypotheses T s m) (hl : ∀ r ∈ T.rules, 0 ≤ maxIdentity r.z ∧ maxIdentity r.z ≤ T.k)
    (hJ0 : 0 ≤ J) (tol : (100 * m ^ 3) ^ 12 ≤ Q) : PrimeNeZeroCondition_39 T maxIdentity s m Q J := by
  obtain ⟨hw, hsum⟩ := forAll hH hl
  exact transfer hH hl hJ0 (chooseQP pre hH tol (fun x hx => (hw x hx).1) hsum)

/-- `preTol_of` fed with the release's three inputs. -/
theorem preTol_imported {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {T : FinDecDepRulesData}
    {maxIdentity : T.V → ℝ} {s : PrimePowerModules.UltrafilterTendstoAtTopRepData} {m Q : ℕ}
    {S : ExplicitBounds.RootAckPrimesLogSizesData d T.n} {b C : ℕ} {J t : ℝ}
    (pre : ExplicitBounds.PrimeLevels.NumFactorialBoundRootAckLevelData S b C J t (100 * m ^ 3))
    (hH : AtomRulesTheory.OrderReductionHypotheses T s m) (hl : ∀ r ∈ T.rules, 0 ≤ maxIdentity r.z ∧ maxIdentity r.z ≤ T.k)
    (hJ0 : 0 ≤ J) (tol : (100 * m ^ 3) ^ 12 ≤ Q) : PrimeNeZeroCondition_39 T maxIdentity s m Q J :=
  preTol_of (fun hH hl => ⟨fun x hx => (forAllDataLeRules hH hl).1 x hx, (forAllDataLeRules hH hl).2.1⟩)
    (fun pre hH tol hw hsum => filterVarArithmetic pre hH tol hw hsum)
    (fun hH hl hJ0 hF => maxIdentity_55 hH hl hJ0 hF) pre hH hl hJ0 tol

/-- The skeleton fed with the release's inputs (imported size of step-7 selection, lifts included). -/
theorem goodPrimeSelection_imported (A : ArithmeticGaussianGeometry) :
    MaxIdentityOrderReductionCondition arithmeticInProof_7 :=
  goodPrimeSelection_of_inputs A (nonempty_arakelovDegree A)
    (fun d => ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.degLog_2 d)
    AbsoluteShtuka.Proof.scaleChoice AbsoluteShtuka.Proof.rootPrimeData_of_lifts
    (fun pre hH hl hJ0 tol => preTol_imported pre hH hl hJ0 tol)

/-- Same statement as the release's step. -/
example (A : ArithmeticGaussianGeometry) : AbsoluteShtuka.Proof.GoodPrimeSelection AbsoluteShtuka.Proof.geometryRule :=
  goodPrimeSelection_imported A

end OwnAbc.S07Degree
/-! ## Check (counts only; `#audit_ours` lists names) -/

open Lean Meta Elab Command in
/-- Number of repository theorems in the closure (same filter as `#audit_ours`). -/
def OwnAbc.S07Degree.repoThms (env : Environment) (c : Name) : NameSet := Id.run do
  let cl := OwnAbc.Audit.closure env c
  let mut out : NameSet := {}
  for n in cl do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless OwnAbc.Audit.isRepoModule mod do continue
    if let some (.thmInfo _) := env.find? n then
      -- projections of Prop-valued structures are field accessors (vocabulary), not proofs
      unless n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" ||
          env.isProjectionFn n do
        out := out.insert n
  return out

open Lean Meta Elab Command in
elab "#audit_count " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let s := OwnAbc.S07Degree.repoThms env c
    logInfo m!"{c}: {s.size} repository theorems"

open Lean Meta Elab Command in
/-- Repository theorems reachable from the *statement* of `c` alone (its type's constants): the vocabulary. -/
def OwnAbc.S07Degree.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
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
      -- a structure in the statement brings its fields' types: push the constructors
      if let .inductInfo iv := ci then
        for d in iv.ctors do
          unless seen.contains d do stack := stack.push d
  let mut out : NameSet := {}
  for n in seen do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless OwnAbc.Audit.isRepoModule mod do continue
    if let some (.thmInfo _) := env.find? n then
      -- projections of Prop-valued structures are field accessors (vocabulary), not proofs
      unless n.isInternal || (n.toString.splitOn "_eq_").length > 1 || n.toString.endsWith ".eq_def" ||
          env.isProjectionFn n do
        out := out.insert n
  return out

open Lean Meta Elab Command in
/-- `#audit_proof c`: repository theorems in the closure of `c` that its statement's vocabulary does not already
reach. "Ours" in the strict sense of the brief, corrected for release definitions whose bodies use theorems. -/
elab "#audit_proof " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07Degree.repoThms env c
    let sb := OwnAbc.S07Degree.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 60}"

open Lean Meta Elab Command in
/-- `#audit_minus a b`: repository theorems in closure(a) but not in closure(b). -/
elab "#audit_minus " a:ident b:ident : command => do
  let env ← getEnv
  let ca ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let cb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let sa := OwnAbc.S07Degree.repoThms env ca
  let sb := OwnAbc.S07Degree.repoThms env cb
  let mut k : Nat := 0
  for n in sa do
    unless sb.contains n do k := k + 1
  logInfo m!"{ca} minus {cb}: {k} repository theorems"

open Lean Meta Elab Command in
/-- Which projections of a structure occur in the closure of `c`. -/
elab "#fields_read " c:ident s:ident : command => do
  let env ← getEnv
  let cc ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  let sn ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo s
  let cl := OwnAbc.Audit.closure env cc
  let some info := getStructureInfo? env sn | throwError "not a structure"
  let mut out : Array String := #[]
  for f in info.fieldNames do
    let pn := sn ++ f
    out := out.push s!"{f}: {if cl.contains pn then "READ" else "-"}"
  let rec_ := cl.contains (sn ++ `rec) || cl.contains (sn ++ `casesOn)
  -- raw `Expr.proj` nodes on the structure (they do not show up as constants)
  let mut projIdx : Array Nat := #[]
  for n in cl do
    if env.isProjectionFn n then continue
    if let some ci := env.find? n then
      if let some v := ci.value? (allowOpaque := true) then
        if let some e := v.find? (fun e => match e with | .proj t _ _ => t == sn | _ => false) then
          if let .proj _ i _ := e then projIdx := projIdx.push i
  logInfo m!"{cc} / {sn}: {", ".intercalate out.toList}; rec/casesOn in closure: {rec_}; raw proj nodes (field indices): {projIdx}"


#audit_proof OwnAbc.S07Degree.hyp_facts OwnAbc.S07Degree.logJ_le_t OwnAbc.S07Degree.scaleData OwnAbc.S07Degree.windowSizes OwnAbc.S07Degree.big_t OwnAbc.S07Degree.tol_le
#audit_proof OwnAbc.S07Degree.goodPrimeSelection_of_inputs OwnAbc.S07Degree.preTol_of
#audit_proof OwnAbc.S07Degree.preTol_imported OwnAbc.S07Degree.goodPrimeSelection_imported AbsoluteShtuka.Proof.goodPrimeSelection_of_geometry
#audit_proof Arithmetic.AbcPolynomialMethod.preTol Arithmetic.AbcPolynomialMethod.maxIdentity_55 Arithmetic.AbcPolynomialMethod.filterVarArithmetic Arithmetic.AbcPolynomialMethod.forAllDataLeRules
#audit_proof AbsoluteShtuka.Proof.rootPrimeData_of_lifts AbsoluteShtuka.Proof.scaleChoice ArithmeticProofFramework.nonempty_arakelovDegree ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.degLog_2
#audit_proof ExplicitBounds.PrimeLevels.LevelLevelData.BaseAlgebraMapCondition.existsDepFinrankBound ExplicitBounds.PrimeLevels.DepPrimesMatrixDepData.IterateClass.zModMembership_8 ExplicitBounds.maxConditionCardCondition Arithmetic.AbcPolynomialMethod.sumLeRel Arithmetic.AbcPolynomialMethod.relLeAdd_2
#audit_minus AbsoluteShtuka.Proof.goodPrimeSelection_of_geometry AbsoluteShtuka.Proof.rootPrimeData_of_lifts
#audit_minus OwnAbc.S07Degree.preTol_imported AbsoluteShtuka.Proof.rootPrimeData_of_lifts
#audit_proof ExplicitBounds.PrimeLevels.DepPrimesMatrixDepData.HasFDerivAtFderivCondition.eval ExplicitBounds.PrimeLevels.logLeLevel
#fields_read AbsoluteShtuka.Proof.rootPrimeData_of_lifts ArithmeticProofFramework.ArakelovDegree.NumberFieldAlgebraMapCondition
#fields_read OwnAbc.S07Degree.preTol_imported ArithmeticProofFramework.ArakelovDegree.NumberFieldAlgebraMapCondition
#fields_read Arithmetic.AbcPolynomialMethod.abc_of_arithmeticGaussianGeometry ArithmeticProofFramework.ArakelovDegree.NumberFieldAlgebraMapCondition
#print axioms OwnAbc.S07Degree.goodPrimeSelection_of_inputs
#print axioms OwnAbc.S07Degree.goodPrimeSelection_imported
