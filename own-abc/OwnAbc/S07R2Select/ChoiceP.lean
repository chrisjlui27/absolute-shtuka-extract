import OwnAbc.Audit
import P.GaussianGeometryEstimates.LevelPackages.ZModMembership

/-!
# Step 7, round 2, piece 3 (c): the lattice metric, the join step, the formula induction and the choice of `p`

Release: `ExplicitBounds.PrimeLevels.DepPrimesMatrixDepData.HasFDerivAtFderivCondition.eval` (formula induction) with
its private join step `valuationPrimesEqZero` (`LevelPackages/LevelDep.lean`), and
`DepPrimesMatrixDepData.IterateClass.zModMembership_8` (choice of `p`, `LevelPackages/ZModMembership.lean`).
Human proof: `part1-steps-6-7.md` §7.2 (Lemmas 7.2.1, 7.2.2, Corollary 7.2.3) and §7.3 (Lemma 7.3.1).

Everything below is ours. The deeper facts enter as hypotheses, collected in `JoinInputs`:

* (C1)/(C2) `SubPrimesLogCondition` — Theorem 6.B's corollaries: `0 ≤ D(U,U') ≤ 4 − deg U − deg U'`,
  `deg U + deg U' − 4 ≤ deg(U ⊔ U')`, `≤ deg(U ⊓ U')`. Release proof inside `atomExpExpNonpos`.
* (I1) `PrimesSubCondition_23` — reduction at `P` moves `⊔`/`⊓` by at most the local join defect `δ_P`.
* (D6) summability of `Σ_ℓ log ℓ · δ_ℓ(U, U')` (`summableGtLog_3`), and closure of step-generated subspaces under
  `⊔`, `⊓` (`submoduleSystemSup/Inf`).

For the choice of `p` two more inputs, both [W] on paper:
* (I2) atom closeness (`IterateClass.levelInProof_8`, second clause): every atom is `(5/Q⁴, 3)`-good.
* (I3) a uniform frame at every window prime (`LevelLevelData.levelInProof_3`, first clause; exceptional set empty).

The K-package numerics are derived here from the *fields* of `AddBoundPowBoundLevelLamLevelData` (projections, not
release theorems). The exceptional-prime calculus (Markov, union bound, pigeonhole, divisors) is round 1's `PrimeSets`,
copied (same proofs).

**Plain math.**
* 7.2.1 (`rd_sup`, `rd_inf`, `rd_triangle`, `rd_sup2`, `rd_inf2`, `abs_val_sub_le`): `rd(X,Y) = val(X⊔Y) − val(X⊓Y)` is a
  pseudo-metric, and `⊔`, `⊓` are 1-Lipschitz in each argument. Only modularity and monotonicity of `val` are used.
* 7.2.2 (`joinStep`): if `T` is `(ρ,c)`-good and `T'` is `(ρ',c')`-good and `c + c' ≤ Q⁹`, then `T ⊔ T'`, `T ⊓ T'` are
  `(ρ+ρ'+Q⁻⁶⁰, c+c'+1)`-good: height by (C2); `Σ_P log P δ_P ≤ (c+c')D₀` by (C1); Markov with `ε = Q⁻⁶⁰` gives at most
  `2(c+c')D₀Q⁶⁰ ≤ μ` new bad primes; at the other primes (I1) + 7.2.1.
* 7.2.3 (`eval_of`): induction over the formula tree; a formula of size `w` is `(w(ρ + Q⁻⁶⁰), w(c+1))`-good.
* 7.3.1 (`choiceP_of`): exceptional primes: `≤ Σ 4·size·μ ≤ 4Qμ` bad for a formula, `≤ 2QJ ≤ 2μ` dividing `M`, `1` equal
  to `q`, `0` without a frame; `(4Q+3)μ ≤ Q⁶⁰μ < #window`, so pigeonhole gives `p`; there every formula's rank moves by
  `≤ size·(5/Q⁴ + Q⁻⁶⁰) ≤ size·6/Q⁴`.
-/

open scoped NNReal BigOperators
noncomputable section

open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic ExplicitBounds
  ExplicitBounds.PrimeLevels
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

namespace OwnAbc.S07R2Select.Choice

/-! ### 7.2.1 The lattice metric (ours, from the two axioms of `RealValuedLattice`) -/

section Metric
variable {L : Type*} [Lattice L] [RealValuedLattice L]
open RealValuedLattice

theorem vmono {a b : L} (h : a ≤ b) : val a ≤ val b := RealValuedLattice.strict.monotone h

/-- Adding `y` gains less on a bigger element. -/
theorem gain_anti {A A' : L} (y : L) (h : A' ≤ A) : val (A ⊔ y) - val A ≤ val (A' ⊔ y) - val A' := by
  have h1 := val_sup_add_val_inf A y
  have h2 := val_sup_add_val_inf A' y
  have h3 : val (A' ⊓ y) ≤ val (A ⊓ y) := vmono (inf_le_inf_right y h)
  linarith

/-- Meeting with `y` loses less on a smaller element. -/
theorem loss_mono {A A' : L} (y : L) (h : A ≤ A') : val A - val (A ⊓ y) ≤ val A' - val (A' ⊓ y) := by
  have h1 := val_sup_add_val_inf A y
  have h2 := val_sup_add_val_inf A' y
  have h3 : val (A ⊔ y) ≤ val (A' ⊔ y) := vmono (sup_le_sup_right h y)
  linarith

theorem rd_sup (a b c : L) : rankDistance (a ⊔ c) (b ⊔ c) ≤ rankDistance a b := by
  have e1 : (a ⊔ c) ⊔ (b ⊔ c) = (a ⊔ c) ⊔ b :=
    le_antisymm (sup_le le_sup_left (sup_le le_sup_right (le_sup_of_le_left le_sup_right)))
      (sup_le le_sup_left (le_sup_of_le_right le_sup_left))
  have e2 : (a ⊔ c) ⊔ (b ⊔ c) = (b ⊔ c) ⊔ a :=
    le_antisymm (sup_le (sup_le le_sup_right (le_sup_of_le_left le_sup_right)) le_sup_left)
      (sup_le le_sup_right (le_sup_of_le_left le_sup_left))
  have m1 := val_sup_add_val_inf (a ⊔ c) (b ⊔ c)
  have m2 := val_sup_add_val_inf a b
  have g1 := gain_anti b (le_sup_left : a ≤ a ⊔ c)
  have g2 := gain_anti a (le_sup_left : b ≤ b ⊔ c)
  rw [sup_comm b a] at g2
  unfold rankDistance
  rw [← e1] at g1
  rw [← e2] at g2
  linarith

theorem rd_inf (a b c : L) : rankDistance (a ⊓ c) (b ⊓ c) ≤ rankDistance a b := by
  have e1 : (a ⊓ c) ⊓ (b ⊓ c) = (a ⊓ c) ⊓ b :=
    le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_left))
      (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
  have e2 : (a ⊓ c) ⊓ (b ⊓ c) = (b ⊓ c) ⊓ a :=
    le_antisymm (le_inf inf_le_right (inf_le_left.trans inf_le_left))
      (le_inf (le_inf inf_le_right (inf_le_left.trans inf_le_right)) inf_le_left)
  have m1 := val_sup_add_val_inf (a ⊓ c) (b ⊓ c)
  have m2 := val_sup_add_val_inf a b
  have l1 := loss_mono b (inf_le_left : a ⊓ c ≤ a)
  have l2 := loss_mono a (inf_le_left : b ⊓ c ≤ b)
  rw [inf_comm b a] at l2
  unfold rankDistance
  rw [← e1] at l1
  rw [← e2] at l2
  linarith

/-- `val(a⊓b) + val(b⊓c) ≤ val b + val(a⊓c)`. -/
theorem meet_ineq (a b c : L) : val (a ⊓ b) + val (b ⊓ c) ≤ val b + val (a ⊓ c) := by
  have m := val_sup_add_val_inf (a ⊓ b) (b ⊓ c)
  have h1 : val ((a ⊓ b) ⊔ (b ⊓ c)) ≤ val b := vmono (sup_le inf_le_right inf_le_left)
  have h2 : val ((a ⊓ b) ⊓ (b ⊓ c)) ≤ val (a ⊓ c) :=
    vmono (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))
  linarith

theorem rd_triangle (a b c : L) : rankDistance a c ≤ rankDistance a b + rankDistance b c := by
  have mac := val_sup_add_val_inf a c
  have mab := val_sup_add_val_inf a b
  have mbc := val_sup_add_val_inf b c
  have t1 := meet_ineq a b c
  have t2 := meet_ineq c b a
  rw [inf_comm c b, inf_comm b a, inf_comm c a] at t2
  unfold rankDistance
  linarith

theorem rd_comm (a b : L) : rankDistance a b = rankDistance b a := by
  unfold rankDistance; rw [sup_comm, inf_comm]

theorem rd_sup2 (a a' b b' : L) :
    rankDistance (a ⊔ a') (b ⊔ b') ≤ rankDistance a b + rankDistance a' b' := by
  have h1 := rd_sup a b a'
  have h2 := rd_sup a' b' b
  rw [sup_comm a' b, sup_comm b' b] at h2
  linarith [rd_triangle (a ⊔ a') (b ⊔ a') (b ⊔ b')]

theorem rd_inf2 (a a' b b' : L) :
    rankDistance (a ⊓ a') (b ⊓ b') ≤ rankDistance a b + rankDistance a' b' := by
  have h1 := rd_inf a b a'
  have h2 := rd_inf a' b' b
  rw [inf_comm a' b, inf_comm b' b] at h2
  linarith [rd_triangle (a ⊓ a') (b ⊓ a') (b ⊓ b')]

theorem abs_val_sub_le (a b : L) : |val a - val b| ≤ rankDistance a b := by
  have h1 : val a ≤ val (a ⊔ b) := vmono le_sup_left
  have h2 : val b ≤ val (a ⊔ b) := vmono le_sup_right
  have h3 : val (a ⊓ b) ≤ val a := vmono inf_le_left
  have h4 : val (a ⊓ b) ≤ val b := vmono inf_le_right
  unfold rankDistance
  rw [abs_le]; constructor <;> linarith

end Metric

/-! ### The exceptional-prime calculus (round 1's `PrimeSets`, same proofs, ours) -/

theorem mono : PrimesCondition_5 := by
  intro A d n S m m' q q' h hm hq
  obtain ⟨B, hB, hBq⟩ := h
  exact ⟨B, le_trans hB hm, fun P hP hPB => hq P hP (hBq P hP hPB)⟩

theorem and2 : PrimesCondition_7 := by
  intro A d n S m m' q q' h h'
  obtain ⟨B, hB, hBq⟩ := h
  obtain ⟨B', hB', hBq'⟩ := h'
  refine ⟨B ∪ B', ?_, fun P hP hPB => ⟨hBq P hP fun h => hPB (Finset.mem_union_left _ h),
    hBq' P hP fun h => hPB (Finset.mem_union_right _ h)⟩⟩
  have : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le B B'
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

theorem half_lt_log (P : Nat.Primes) : (1 / 2 : ℝ) < Real.log (P : ℕ) := by
  have h2 : (2 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.two_le
  have hl : Real.log 2 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_le_log (by norm_num) h2
  have := Real.log_two_gt_d9
  linarith

theorem markov : PrimesLogCondition_10 := by
  intro A d n S f T ε hf hε hT
  classical
  set B := S.idealNeZero.filter fun P => ε < f P
  refine ⟨B, ?_, fun P hP hPB => ?_⟩
  · have hsum : ∑ P ∈ B, f P * Real.log (P : ℕ) ≤ T := hT B
    have hlow : ∑ P ∈ B, ε / 2 ≤ ∑ P ∈ B, f P * Real.log (P : ℕ) := by
      refine Finset.sum_le_sum fun P hP => ?_
      have hfP : ε < f P := (Finset.mem_filter.1 hP).2
      have hl := half_lt_log P
      nlinarith
    rw [Finset.sum_const, nsmul_eq_mul] at hlow
    rw [le_div_iff₀ hε]
    linarith
  · by_contra hc
    exact hPB (Finset.mem_filter.2 ⟨hP, lt_of_not_ge hc⟩)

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

/-- Union bound over a list (ours; release private `sumGt_18`). -/
theorem listUnion {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n)
    {α : Type} (sz : α → ℕ) (c : ℝ) (r : α → Nat.Primes → Prop) :
    ∀ l : List α, (∀ x ∈ l, S.PrimesCardCondition_2 (sz x * c) (r x)) →
      S.PrimesCardCondition_2 ((l.map sz).sum * c) fun P => ∀ x ∈ l, r x P := by
  intro l
  induction l with
  | nil =>
    intro _
    refine mono S 0 _ _ _ (all S (fun _ => True) fun _ _ => trivial) (by simp) ?_
    simp
  | cons x l ih =>
    intro hl
    refine mono S _ _ _ _ (and2 S _ _ _ _ (hl x List.mem_cons_self)
      (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))) (by simp [add_mul]) ?_
    rintro P - ⟨hx, hl⟩ y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hx, hl y hy]

/-! ### Formula trees (ours) -/

theorem size_pos {α : Type} (x : submoduleInProof_6 α) : 1 ≤ subalgebraMvPolynomial_2 x := by
  induction x with
  | atom a => exact le_rfl
  | sup x y ih _ => exact ih.trans (Nat.le_add_right ..)
  | inf x y ih _ => exact ih.trans (Nat.le_add_right ..)

theorem fa_mono {α : Type} {q q' : α → Prop} (hq : ∀ a, q a → q' a) :
    ∀ x : submoduleInProof_6 α, x.ForAllDataInProof q → x.ForAllDataInProof q'
  | .atom a, h => hq a h
  | .sup x y, h => ⟨fa_mono hq x h.1, fa_mono hq y h.2⟩
  | .inf x y, h => ⟨fa_mono hq x h.1, fa_mono hq y h.2⟩

/-! ### K-package numerics, from the fields of `AddBoundPowBoundLevelLamLevelData` (ours) -/

section Numerics
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {K : LevelLevelData d n}

theorem Q100 (h : K.AddBoundPowBoundLevelLamLevelData) : (100 : ℝ) ≤ (K.Q : ℝ) := by
  exact_mod_cast h.hLe_4

theorem Qpow_pos (h : K.AddBoundPowBoundLevelLamLevelData) (i : ℕ) : (0 : ℝ) < (K.Q : ℝ) ^ i := by
  have := Q100 h; positivity

theorem Qpow_mono (h : K.AddBoundPowBoundLevelLamLevelData) {i j : ℕ} (hij : i ≤ j) :
    (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  pow_le_pow_right₀ (by linarith [Q100 h]) hij

theorem J_pos (h : K.AddBoundPowBoundLevelLamLevelData) : 0 < K.J :=
  lt_of_lt_of_le (Qpow_pos h 60) h.powBoundInProof_9

theorem D0_pos (h : K.AddBoundPowBoundLevelLamLevelData) : 0 < K.D₀ :=
  lt_of_lt_of_le (J_pos h) h.low.2.2.1

theorem mu_nonneg (h : K.AddBoundPowBoundLevelLamLevelData) : 0 ≤ K.μ :=
  le_trans h.lamBinEntropy_2.1 h.lamBinEntropy_2.2.1

/-- `Q²⁰ D₀ ≤ μ / Q⁶⁰`. -/
theorem D0_mu (h : K.AddBoundPowBoundLevelLamLevelData) : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ := by
  have hη : K.level.η * K.μ ≤ K.μ / (K.Q : ℝ) ^ 60 := by
    rw [div_eq_mul_one_div, mul_comm K.μ]
    exact mul_le_mul_of_nonneg_right h.trace.2 (mu_nonneg h)
  have := le_trans h.lamBinEntropy_2.2.2 hη
  rwa [le_div_iff₀ (Qpow_pos h 60)] at this

/-- The count in the join step (release private `powBoundInProof_309`). -/
theorem joinCount (h : K.AddBoundPowBoundLevelLamLevelData) {c c' : ℕ} (hc : c + c' ≤ K.Q ^ 9) :
    2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have hc' : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  have hD := D0_pos h
  have h9 : 2 * (K.Q : ℝ) ^ 9 ≤ (K.Q : ℝ) ^ 20 := by
    have : (K.Q : ℝ) ^ 20 = (K.Q : ℝ) ^ 9 * (K.Q : ℝ) ^ 11 := by rw [← pow_add]
    rw [this]
    have h11 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 11 := le_trans (Q100 h) (by
      simpa using Qpow_mono h (i := 1) (j := 11) (by norm_num))
    nlinarith [Qpow_pos h 9]
  have h2 : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by nlinarith
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right h2 (Qpow_pos h 60).le).trans (D0_mu h)

theorem QJ_le_mu (h : K.AddBoundPowBoundLevelLamLevelData) : (K.Q : ℝ) * K.J ≤ K.μ := by
  have h1 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 20 * (K.Q : ℝ) ^ 60 := by
    have := Qpow_mono h (i := 1) (j := 80) (by norm_num)
    rw [pow_one] at this; rw [← pow_add]; exact this
  have hJ := J_pos h
  have hJD : K.J ≤ K.D₀ := h.low.2.2.1
  calc (K.Q : ℝ) * K.J ≤ (K.Q : ℝ) ^ 20 * (K.Q : ℝ) ^ 60 * K.D₀ :=
        mul_le_mul h1 hJD hJ.le (by positivity)
    _ = (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 := by ring
    _ ≤ K.μ := D0_mu h

end Numerics

/-! ### 7.2.2 The join step and 7.2.3 the formula induction (ours) -/

/-- The inputs of the join step that we do not prove: (C1)/(C2), (I1), and the lattice-system facts. -/
structure JoinInputs (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) : Prop where
  /-- (C1)/(C2): Theorem 6.B's corollaries. -/
  C1 : AtomToRealNonnegTheory.SubPrimesLogCondition
  /-- (I1): reduction moves joins and meets by at most the local join defect. -/
  I1 : AtomToRealNonnegTheory.PrimesSubCondition_23
  /-- (D6): the defect series converges. -/
  summ : ∀ {U U' : A.M.Sub Unit}, A.IsStepGenerated U → A.IsStepGenerated U' →
    Summable fun ℓ : Nat.Primes => Real.log (ℓ : ℕ) * A.localJoinDefect ℓ U U'
  /-- step-generated subspaces form a sublattice. -/
  sup : ∀ {U U' : A.M.Sub Unit}, A.IsStepGenerated U → A.IsStepGenerated U' → A.IsStepGenerated (U ⊔ U')
  inf : ∀ {U U' : A.M.Sub Unit}, A.IsStepGenerated U → A.IsStepGenerated U' → A.IsStepGenerated (U ⊓ U')

section Join
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : DepPrimesMatrixDepData K dep τ}

/-- Monotonicity of goodness (release `HasFDerivAtFderivCondition.mono`). -/
theorem monoH (h : K.AddBoundPowBoundLevelLamLevelData) {T : A.M.Sub Unit}
    {U : primesSubmodule A n (matrixInProof_2 dep)} {ϱ ϱ' : ℝ} {c c' : ℕ}
    (hT : a.HasFDerivAtFderivCondition T U ϱ c) (hle : ϱ ≤ ϱ') (hc : c ≤ c') :
    a.HasFDerivAtFderivCondition T U ϱ' c' := by
  obtain ⟨h1, h2, h3⟩ := hT
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right hc' (D0_pos h).le),
    mono K.level _ _ _ _ h3 (mul_le_mul_of_nonneg_right hc' (mu_nonneg h))
      fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans hle⟩⟩

/-- **Lemma 7.2.2 (the join step), ours.** -/
theorem joinStep (J : JoinInputs A d) (h : K.AddBoundPowBoundLevelLamLevelData) {T T' : A.M.Sub Unit}
    {U U' : primesSubmodule A n (matrixInProof_2 dep)} {ϱ ϱ' : ℝ} {c c' : ℕ}
    (hT : a.HasFDerivAtFderivCondition T U ϱ c) (hT' : a.HasFDerivAtFderivCondition T' U' ϱ' c')
    (hc : c + c' ≤ K.Q ^ 9) :
    a.HasFDerivAtFderivCondition (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + ϱ' + 1 / (K.Q : ℝ) ^ 60)
        (c + c' + 1) ∧
      a.HasFDerivAtFderivCondition (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + ϱ' + 1 / (K.Q : ℝ) ^ 60)
        (c + c' + 1) := by
  obtain ⟨hTs, hTh, hTp⟩ := hT
  obtain ⟨hT's, hT'h, hT'p⟩ := hT'
  -- (C1), (C2)
  obtain ⟨-, hi, hsupdeg, hinfdeg⟩ := J.C1 A d T T' hTs hT's
  have hD := D0_pos h
  -- Σ_P log P δ_P ≤ (c + c') D₀
  have hdef : ∀ s : Finset Nat.Primes,
      ∑ P ∈ s, A.localJoinDefect P T T' * Real.log (P : ℕ) ≤ ((c : ℝ) + c') * K.D₀ := by
    intro s
    have le : ∑ P ∈ s, Real.log (P : ℕ) * A.localJoinDefect P T T' ≤
        ∑' P : Nat.Primes, Real.log (P : ℕ) * A.localJoinDefect P T T' :=
      (J.summ hTs hT's).sum_le_tsum s fun P _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    unfold AtomToRealNonnegTheory.primesLog_4 at hi
    simp only [mul_comm (A.localJoinDefect _ T T')]
    linarith
  -- Markov over primes with ε = Q⁻⁶⁰
  have hnew := markov K.level (fun P => A.localJoinDefect P T T') _ (1 / (K.Q : ℝ) ^ 60)
    (fun _ => ENNReal.toReal_nonneg) (by have := Qpow_pos h 60; positivity) hdef
  have hboth := and2 K.level _ _ _ _ (and2 K.level _ _ _ _ hTp hT'p) hnew
  have hcount : (c : ℝ) * K.μ + c' * K.μ + 2 * (((c : ℝ) + c') * K.D₀) / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast; linarith [joinCount h hc]
  refine ⟨⟨J.sup hTs hT's, ?_, mono K.level _ _ _ _ hboth hcount
      fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩,
    ⟨J.inf hTs hT's, ?_, mono K.level _ _ _ _ hboth hcount
      fun P _ hP => ⟨hP.1.1.1, fun E hE => ?_⟩⟩⟩
  · push_cast; linarith
  · linarith [(J.I1 A d P T T' hTs hT's).1, rd_sup2 (A.red P T) (A.red P T') (U P E) (U' P E),
      rd_triangle (A.red P (T ⊔ T')) (A.red P T ⊔ A.red P T') (U P E ⊔ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]
  · push_cast; linarith
  · linarith [(J.I1 A d P T T' hTs hT's).2, rd_inf2 (A.red P T) (A.red P T') (U P E) (U' P E),
      rd_triangle (A.red P (T ⊓ T')) (A.red P T ⊓ A.red P T') (U P E ⊓ U' P E),
      hP.1.1.2 E hE, hP.1.2.2 E hE, hP.2]

theorem evalAux (J : JoinInputs A d) (h : K.AddBoundPowBoundLevelLamLevelData) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → primesSubmodule A n (matrixInProof_2 dep)) (ϱ : ℝ) (c : ℕ)
    (x : submoduleInProof_6 α)
    (hx : x.ForAllDataInProof fun i => a.HasFDerivAtFderivCondition (f i) (U i) ϱ c)
    (hw : subalgebraMvPolynomial_2 x * (c + 1) ≤ K.Q ^ 9) :
    a.HasFDerivAtFderivCondition (x.eval f) (fun P E => x.eval fun i => U i P E)
      (subalgebraMvPolynomial_2 x * ϱ + ((subalgebraMvPolynomial_2 x : ℝ) - 1) * (1 / (K.Q : ℝ) ^ 60))
      (subalgebraMvPolynomial_2 x * (c + 1) - 1) := by
  induction x with
  | atom i =>
    exact monoH h hx (by simp [subalgebraMvPolynomial_2]) (by simp [subalgebraMvPolynomial_2])
  | sup x y ihx ihy =>
    have hwx := Nat.mul_le_mul_right (c + 1) (size_pos x)
    have hwy := Nat.mul_le_mul_right (c + 1) (size_pos y)
    change (subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y) * (c + 1) ≤ _ at hw
    rw [add_mul] at hw
    have hXY := joinStep J h (ihx hx.1 (by omega)) (ihy hx.2 (by omega)) (by omega)
    refine monoH h hXY.1 (le_of_eq ?_) (le_of_eq ?_)
    · simp only [subalgebraMvPolynomial_2]; push_cast; ring
    · simp only [subalgebraMvPolynomial_2]; rw [add_mul]; omega
  | inf x y ihx ihy =>
    have hwx := Nat.mul_le_mul_right (c + 1) (size_pos x)
    have hwy := Nat.mul_le_mul_right (c + 1) (size_pos y)
    change (subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y) * (c + 1) ≤ _ at hw
    rw [add_mul] at hw
    have hXY := joinStep J h (ihx hx.1 (by omega)) (ihy hx.2 (by omega)) (by omega)
    refine monoH h hXY.2 (le_of_eq ?_) (le_of_eq ?_)
    · simp only [subalgebraMvPolynomial_2]; push_cast; ring
    · simp only [subalgebraMvPolynomial_2]; rw [add_mul]; omega

/-- **Corollary 7.2.3 (the formula induction), ours.** Same statement as the release
`HasFDerivAtFderivCondition.eval`, with `JoinInputs` in place of the package `hs`. -/
theorem eval_of (J : JoinInputs A d) (h : K.AddBoundPowBoundLevelLamLevelData) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → primesSubmodule A n (matrixInProof_2 dep)) (ϱ : ℝ) (c : ℕ)
    (x : submoduleInProof_6 α)
    (hx : x.ForAllDataInProof fun i => a.HasFDerivAtFderivCondition (f i) (U i) ϱ c)
    (hw : subalgebraMvPolynomial_2 x * (c + 1) ≤ K.Q ^ 9) :
    a.HasFDerivAtFderivCondition (x.eval f) (fun P E => x.eval fun i => U i P E)
      (subalgebraMvPolynomial_2 x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (subalgebraMvPolynomial_2 x * (c + 1)) := by
  refine monoH h (evalAux J h f U ϱ c x hx hw) ?_ (Nat.sub_le _ _)
  have : (1 : ℝ) ≤ subalgebraMvPolynomial_2 x := by exact_mod_cast size_pos x
  have : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by have := Qpow_pos h 60; positivity
  nlinarith

/-! ### 7.3.1 The choice of `p` (ours) -/

/-- **Lemma 7.3.1 (the good prime `p`), ours.** The release statement of `IterateClass.zModMembership_8`, with
(I2) atom closeness and (I3) the frame lemma as hypotheses, and `JoinInputs` for the formula induction. -/
theorem choiceP_of (J : JoinInputs A d) (V : a.IterateClass) (h : K.AddBoundPowBoundLevelLamLevelData)
    -- (I2): atoms are (5/Q⁴, 3)-good
    (hI2 : ∀ i, a.DepConditionCondition_24 i →
      a.HasFDerivAtFderivCondition (V.subInProof_29 i)
        (a.primesSubmoduleMatrix i.y i.s i.t (i.β * K.levelInProof_5)) (5 / (K.Q : ℝ) ^ 4) 3)
    -- (I3): a uniform frame at every window prime (exceptional set empty)
    (hI3 : SubalgebraDifferentiableOnCondition.AddSubmonoidIsOpenIsOpenAnalyticOn K.level a.frame K.π 0)
    (𝒲 : List (submoduleInProof_6 (G.DepTightData dep (ι → ℤ)))) (M : ℤ)
    (hallImpl : ∀ x ∈ 𝒲, x.ForAllDataInProof a.DepConditionCondition_24)
    (hw : (𝒲.map subalgebraMvPolynomial_2).sum ≤ K.Q) (hM : M ≠ 0) (hMle : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ P ∈ K.level.idealNeZero, P ≠ a.q ∧ ¬ ((P : ℕ) : ℤ) ∣ M ∧
      ∃ E : matrixInProof_2 dep → ResidueGeometry.MixedSampleSpace → ZMod ((P : ℕ) ^ n),
        ResidueGeometry.IsUniformLocal (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲,
        |RealValuedLattice.val (x.eval V.subInProof_29) -
          RealValuedLattice.val (x.eval fun i => a.primesSubmoduleMatrix i.y i.s i.t (i.β * K.levelInProof_5) P E)| ≤
            subalgebraMvPolynomial_2 x * (6 / (K.Q : ℝ) ^ 4) := by
  have hμ : 0 ≤ K.μ := mu_nonneg h
  have hQ100 : 100 ≤ K.Q := h.hLe_4
  -- every formula is good outside 4·size·μ primes
  have hform : ∀ x ∈ 𝒲, K.level.PrimesCardCondition_2 (subalgebraMvPolynomial_2 x * (4 * K.μ)) fun P => P ≠ a.q ∧
      ∀ E, ZModCondition_2 ((P : ℕ) ^ n) a.frame E (90 * K.π) →
        RealValuedLattice.rankDistance (A.red P (x.eval V.subInProof_29))
          (x.eval fun i => a.primesSubmoduleMatrix i.y i.s i.t (i.β * K.levelInProof_5) P E) ≤
            subalgebraMvPolynomial_2 x * (5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 60) := by
    intro x hx
    have hle : subalgebraMvPolynomial_2 x ≤ K.Q :=
      (List.le_sum_of_mem (List.mem_map_of_mem hx)).trans hw
    have hQ9 : 4 * K.Q ≤ K.Q ^ 9 := by
      have h2 : K.Q ^ 2 ≤ K.Q ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
      nlinarith
    have hsize : subalgebraMvPolynomial_2 x * (3 + 1) ≤ K.Q ^ 9 := by omega
    have htr := eval_of J h V.subInProof_29
      (fun i => a.primesSubmoduleMatrix i.y i.s i.t (i.β * K.levelInProof_5)) (5 / (K.Q : ℝ) ^ 4) 3 x
      (fa_mono (fun i hi => hI2 i hi) x (hallImpl x hx)) hsize
    exact mono K.level _ _ _ _ htr.2.2 (le_of_eq (by push_cast; ring)) fun P _ hP => hP
  have hNeq : K.level.PrimesCardCondition_2 1 fun P => P ≠ a.q :=
    ⟨{a.q}, by simp, fun P _ hP => by simpa using hP⟩
  -- the count: (4Q + 3) μ ≤ Q⁶⁰ μ < #window
  have hcard : ((𝒲.map subalgebraMvPolynomial_2).sum : ℝ) * (4 * K.μ) + 2 * (K.Q * K.J) + 1 + 0 <
      K.level.idealNeZero.card := by
    refine lt_of_le_of_lt ?_ h.logBound
    have h₁ : ((𝒲.map subalgebraMvPolynomial_2).sum : ℝ) * (4 * K.μ) ≤ K.Q * (4 * K.μ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by linarith)
    have h₂ := QJ_le_mu h
    have hQ1 : (1 : ℝ) ≤ K.Q := by linarith [Q100 h]
    have hμ1 : 1 ≤ K.μ := by
      have hJ1 : (1 : ℝ) ≤ K.J := le_trans (one_le_pow₀ hQ1) h.powBoundInProof_9
      nlinarith
    have h₃ : 4 * (K.Q : ℝ) + 3 ≤ (K.Q : ℝ) ^ 60 := by
      have := Qpow_mono h (i := 2) (j := 60) (by norm_num)
      nlinarith [Q100 h]
    have h₄ : (4 * (K.Q : ℝ) + 3) * K.μ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right h₃ hμ
    nlinarith
  obtain ⟨P, hPW, ⟨⟨hForm, hPM⟩, hPq⟩, E, hE⟩ := pigeon K.level _ _
    (and2 K.level _ _ _ _ (and2 K.level _ _ _ _
      (and2 K.level _ _ _ _ (listUnion K.level subalgebraMvPolynomial_2 (4 * K.μ) _ 𝒲 hform)
        (divisors K.level M (K.Q * K.J) hM hMle)) hNeq) hI3) hcard
  refine ⟨P, hPW, hPq, hPM.1, E, hE.1, fun x hx => ?_⟩
  have hd := (hForm x hx).2 E ⟨hE.1, hE.2.trans (by linarith [h.arithmeticOrder.1])⟩
  have hQ : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (Qpow_pos h 4) (Qpow_mono h (by norm_num))
  have hval : RealValuedLattice.val (A.red P (x.eval V.subInProof_29)) =
      RealValuedLattice.val (x.eval V.subInProof_29) := A.rank_red P _
  rw [← hval]
  refine (abs_val_sub_le _ _).trans (hd.trans ?_)
  have h6 : (6 : ℝ) / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 4 := by ring
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end Join

/-! ### Consistency: the release's inputs discharge every hypothesis -/

theorem joinInputs_imported (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) : JoinInputs A d := by
  obtain ⟨-, -, hI, -, -, -, -, hR, -⟩ := AtomToRealNonnegTheory.atomExpExpNonpos
  exact ⟨hI, hR, fun hU hU' => AddNeTopToRealLeAddTheory.summableGtLog_3 d hU hU',
    fun hU hU' => ArithmeticGaussianGeometry.submoduleSystemSup hU hU',
    fun hU hU' => ArithmeticGaussianGeometry.submoduleSystemInf hU hU'⟩

theorem choiceP_imported {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : DepPrimesMatrixDepData K dep τ}
    (V : a.IterateClass) (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ)
    (𝒲 : List (submoduleInProof_6 (G.DepTightData dep (ι → ℤ)))) (M : ℤ)
    (hallImpl : ∀ x ∈ 𝒲, x.ForAllDataInProof a.DepConditionCondition_24)
    (hw : (𝒲.map subalgebraMvPolynomial_2).sum ≤ K.Q) (hM : M ≠ 0) (hMle : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ P ∈ K.level.idealNeZero, P ≠ a.q ∧ ¬ ((P : ℕ) : ℤ) ∣ M ∧
      ∃ E : matrixInProof_2 dep → ResidueGeometry.MixedSampleSpace → ZMod ((P : ℕ) ^ n),
        ResidueGeometry.IsUniformLocal (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲,
        |RealValuedLattice.val (x.eval V.subInProof_29) -
          RealValuedLattice.val (x.eval fun i => a.primesSubmoduleMatrix i.y i.s i.t (i.β * K.levelInProof_5) P E)| ≤
            subalgebraMvPolynomial_2 x * (6 / (K.Q : ℝ) ^ 4) :=
  choiceP_of (joinInputs_imported A d) V h (fun i hi => (V.levelInProof_8 h hs i hi).2)
    (LevelLevelData.levelInProof_3 h (Z' := a.frame) 1 a.hElimGt (fun α => (a.size α).2)
      (cardBound_13 h hs).2.2).1
    𝒲 M hallImpl hw hM hMle

end OwnAbc.S07R2Select.Choice

/-! ## Audit (same definitions as `OwnAbc/S07Degree`; `#audit_proof` = repository theorems beyond the statement's
vocabulary) -/

open Lean Meta Elab Command in
def OwnAbc.S07R2Select.Choice.repoThms (env : Environment) (c : Name) : NameSet := Id.run do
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
def OwnAbc.S07R2Select.Choice.vocabThms (env : Environment) (c : Name) : NameSet := Id.run do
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
elab "#audit_proof_Choice " ids:ident* : command => do
  let env ← getEnv
  for id in ids do
    let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let sa := OwnAbc.S07R2Select.Choice.repoThms env c
    let sb := OwnAbc.S07R2Select.Choice.vocabThms env c
    let mut extra : Array Name := #[]
    for n in sa do
      unless sb.contains n do extra := extra.push n
    logInfo m!"{c}: {sa.size} repository theorems in closure, {sb.size} reached by the statement's vocabulary, {extra.size} beyond the vocabulary: {(extra.qsort (·.toString < ·.toString)).toList.take 25}"

#audit_ours OwnAbc.S07R2Select.Choice.rd_sup
#audit_ours OwnAbc.S07R2Select.Choice.rd_inf
#audit_ours OwnAbc.S07R2Select.Choice.rd_triangle
#audit_ours OwnAbc.S07R2Select.Choice.rd_sup2
#audit_ours OwnAbc.S07R2Select.Choice.abs_val_sub_le
#audit_ours OwnAbc.S07R2Select.Choice.markov
#audit_ours OwnAbc.S07R2Select.Choice.divisors
#audit_ours OwnAbc.S07R2Select.Choice.size_pos
#audit_proof_Choice OwnAbc.S07R2Select.Choice.joinCount OwnAbc.S07R2Select.Choice.QJ_le_mu OwnAbc.S07R2Select.Choice.listUnion OwnAbc.S07R2Select.Choice.monoH OwnAbc.S07R2Select.Choice.joinStep OwnAbc.S07R2Select.Choice.eval_of OwnAbc.S07R2Select.Choice.choiceP_of OwnAbc.S07R2Select.Choice.joinInputs_imported OwnAbc.S07R2Select.Choice.choiceP_imported ExplicitBounds.PrimeLevels.DepPrimesMatrixDepData.HasFDerivAtFderivCondition.eval ExplicitBounds.PrimeLevels.DepPrimesMatrixDepData.IterateClass.zModMembership_8 ExplicitBounds.AtomToRealNonnegTheory.atomExpExpNonpos ArithmeticProofFramework.AddNeTopToRealLeAddTheory.summableGtLog_3 ExplicitBounds.PrimeLevels.DepPrimesMatrixDepData.IterateClass.levelInProof_8 ExplicitBounds.PrimeLevels.LevelLevelData.levelInProof_3 ExplicitBounds.PrimeLevels.cardBound_13 ExplicitBounds.maxConditionCardCondition
#print axioms OwnAbc.S07R2Select.Choice.eval_of
#print axioms OwnAbc.S07R2Select.Choice.choiceP_of
#print axioms OwnAbc.S07R2Select.Choice.choiceP_imported
