import Mathlib

/-!
# Prime selection as elementary counting

The research tracks found that the *choice* of the prime in the rational-abc argument is elementary counting:
Markov's inequality for each defect, a union bound over finitely many defects and the prime divisors of `M`,
and pigeonhole inside a window of primes `[J^10, 2 J^10]`. This file proves that counting, with no geometry
and only Mathlib.

It does **not** prove, or claim, that the prime it selects satisfies `Arithmetic.IntegerPrimeVanishingCriterion`,
and it gives no bound on the criterion's prime. Turning "all defects `≤ ε`" into vanishing is the part the
geometry is for.

* `card_filter_lt_mul_le`: Markov. If `f ≥ 0` on `s` and `∑_{s} f ≤ T`, then `ε · #{P ∈ s | ε < f P} ≤ T`.
* `exists_mem_forall_not_of_sum_card_lt`: union bound plus pigeonhole for finitely many bad predicates.
* `pow_card_filter_dvd_le`, `card_filter_dvd_mul_log_le`: if every element of a set `s` of primes is `≥ m`,
  then at most `log |M| / log m` of them divide `M ≠ 0`.
* `exists_prime_good`: everything together. If `(∑ Tᵢ)/ε + log |M| / log m < #s`, some `p ∈ s` has
  `p ∤ M` and every defect `≤ ε`.
* `windowPrimes` (the same definition as the release's `ExplicitBounds.primesInProof_5`) and `mem_windowPrimes_bounds`.
-/

namespace AbsoluteShtuka.PrimeSelection

/-- Markov's inequality on a finset: if `f ≥ 0` on `s` and `∑_{P ∈ s} f P ≤ T`, then
`ε * #{P ∈ s | ε < f P} ≤ T`. -/
theorem card_filter_lt_mul_le {α : Type*} (s : Finset α) (f : α → ℝ) {T ε : ℝ}
    (hf : ∀ P ∈ s, 0 ≤ f P) (hT : ∑ P ∈ s, f P ≤ T) :
    ε * ((s.filter fun P => ε < f P).card : ℝ) ≤ T := by
  have h1 : (s.filter fun P => ε < f P).card • ε ≤ ∑ P ∈ s.filter (fun P => ε < f P), f P :=
    Finset.card_nsmul_le_sum _ _ _ (fun P hP => le_of_lt (Finset.mem_filter.1 hP).2)
  have h2 : ∑ P ∈ s.filter (fun P => ε < f P), f P ≤ ∑ P ∈ s, f P :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun P hP _ => hf P hP)
  rw [nsmul_eq_mul] at h1
  have h3 : ε * ((s.filter fun P => ε < f P).card : ℝ) = ((s.filter fun P => ε < f P).card : ℝ) * ε :=
    mul_comm _ _
  linarith

/-- Union bound plus pigeonhole: if the bad sets of finitely many predicates have total size `< #s`, some
element of `s` is bad for none of them. -/
theorem exists_mem_forall_not_of_sum_card_lt {α ι : Type*} [DecidableEq α] (s : Finset α) (I : Finset ι)
    (bad : ι → α → Prop) [∀ i, DecidablePred (bad i)]
    (h : ∑ i ∈ I, (s.filter (bad i)).card < s.card) :
    ∃ P ∈ s, ∀ i ∈ I, ¬ bad i P := by
  have hU : (I.biUnion fun i => s.filter (bad i)).card < s.card :=
    lt_of_le_of_lt Finset.card_biUnion_le h
  obtain ⟨P, hPs, hPU⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
  refine ⟨P, hPs, fun i hi hbad => hPU ?_⟩
  exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_filter.2 ⟨hPs, hbad⟩⟩

/-- If every element of a set `s` of primes is `≥ m`, the primes in `s` dividing `M ≠ 0` satisfy
`m ^ #{p ∈ s | p ∣ M} ≤ |M|`. -/
theorem pow_card_filter_dvd_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (m : ℕ) (hm : ∀ p ∈ s, m ≤ p)
    (M : ℤ) (hM : M ≠ 0) :
    m ^ (s.filter fun p : ℕ => (p : ℤ) ∣ M).card ≤ M.natAbs := by
  have hdvd : (∏ p ∈ s.filter (fun p : ℕ => (p : ℤ) ∣ M), p) ∣ M.natAbs :=
    Finset.prod_primes_dvd M.natAbs (fun p hp => (hs p (Finset.mem_filter.1 hp).1).prime)
      (fun p hp => Int.natCast_dvd.1 (Finset.mem_filter.1 hp).2)
  have hle : (∏ p ∈ s.filter (fun p : ℕ => (p : ℤ) ∣ M), p) ≤ M.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 hM) hdvd
  have hpow : m ^ (s.filter fun p : ℕ => (p : ℤ) ∣ M).card ≤
      ∏ p ∈ s.filter (fun p : ℕ => (p : ℤ) ∣ M), p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => hm p (Finset.mem_filter.1 hp).1)
  exact hpow.trans hle

/-- Logarithmic form: `#{p ∈ s | p ∣ M} · log m ≤ log |M|`. -/
theorem card_filter_dvd_mul_log_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (m : ℕ) (hm0 : 0 < m)
    (hm : ∀ p ∈ s, m ≤ p) (M : ℤ) (hM : M ≠ 0) :
    ((s.filter fun p : ℕ => (p : ℤ) ∣ M).card : ℝ) * Real.log (m : ℝ) ≤ Real.log (M.natAbs : ℝ) := by
  have hnat := pow_card_filter_dvd_le s hs m hm M hM
  have hcast : (m : ℝ) ^ (s.filter fun p : ℕ => (p : ℤ) ∣ M).card ≤ (M.natAbs : ℝ) := by
    exact_mod_cast hnat
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hpos : (0 : ℝ) < (m : ℝ) ^ (s.filter fun p : ℕ => (p : ℤ) ∣ M).card := pow_pos hmR _
  have hlog := Real.log_le_log hpos hcast
  rw [Real.log_pow] at hlog
  exact hlog

/-- Selection. Let `s` be a set of primes, all `≥ m > 1`, let `M ≠ 0`, and let `f i ≥ 0` (`i ∈ I`) be defect
functions with `∑_{p ∈ s} f i p ≤ T i`. If `(∑ T i)/ε + log |M| / log m < #s`, then some `p ∈ s` has `p ∤ M` and
`f i p ≤ ε` for every `i ∈ I`. -/
theorem exists_prime_good {ι : Type*} (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (m : ℕ) (hm1 : 1 < m)
    (hm : ∀ p ∈ s, m ≤ p) (M : ℤ) (hM : M ≠ 0) (I : Finset ι) (f : ι → ℕ → ℝ) (T : ι → ℝ) {ε : ℝ}
    (hε : 0 < ε) (hf : ∀ i ∈ I, ∀ p ∈ s, 0 ≤ f i p) (hT : ∀ i ∈ I, ∑ p ∈ s, f i p ≤ T i)
    (hcount : (∑ i ∈ I, T i) / ε + Real.log (M.natAbs : ℝ) / Real.log (m : ℝ) < (s.card : ℝ)) :
    ∃ p ∈ s, ¬ (p : ℤ) ∣ M ∧ ∀ i ∈ I, f i p ≤ ε := by
  have hm1R : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos hm1R
  have hD : ((s.filter fun p : ℕ => (p : ℤ) ∣ M).card : ℝ) ≤
      Real.log (M.natAbs : ℝ) / Real.log (m : ℝ) := by
    rw [le_div_iff₀ hlogm]
    exact card_filter_dvd_mul_log_le s hs m (by omega) hm M hM
  have hB : ∀ i ∈ I, ((s.filter fun p : ℕ => ε < f i p).card : ℝ) ≤ T i / ε := by
    intro i hi
    rw [le_div_iff₀ hε, mul_comm]
    exact card_filter_lt_mul_le s (f i) (hf i hi) (hT i hi)
  have hBsum : ∑ i ∈ I, ((s.filter fun p : ℕ => ε < f i p).card : ℝ) ≤ (∑ i ∈ I, T i) / ε := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum hB
  have hU : ((s.filter fun p : ℕ => (p : ℤ) ∣ M) ∪
        I.biUnion (fun i => s.filter fun p : ℕ => ε < f i p)).card ≤
      (s.filter fun p : ℕ => (p : ℤ) ∣ M).card + ∑ i ∈ I, (s.filter fun p : ℕ => ε < f i p).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
  have hUR : (((s.filter fun p : ℕ => (p : ℤ) ∣ M) ∪
        I.biUnion (fun i => s.filter fun p : ℕ => ε < f i p)).card : ℝ) ≤
      ((s.filter fun p : ℕ => (p : ℤ) ∣ M).card : ℝ) +
        ∑ i ∈ I, ((s.filter fun p : ℕ => ε < f i p).card : ℝ) := by
    exact_mod_cast hU
  have hltR : (((s.filter fun p : ℕ => (p : ℤ) ∣ M) ∪
        I.biUnion (fun i => s.filter fun p : ℕ => ε < f i p)).card : ℝ) < (s.card : ℝ) := by
    linarith
  have hlt : ((s.filter fun p : ℕ => (p : ℤ) ∣ M) ∪
        I.biUnion (fun i => s.filter fun p : ℕ => ε < f i p)).card < s.card := by
    exact_mod_cast hltR
  obtain ⟨p, hps, hpU⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨p, hps, fun hdvd => hpU (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hps, hdvd⟩)), ?_⟩
  intro i hi
  by_contra hlt'
  have hlt'' : ε < f i p := not_le.1 hlt'
  exact hpU (Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_filter.2 ⟨hps, hlt''⟩⟩))

/-- The prime window `[⌈J^10⌉, ⌊2 J^10⌋]`. Same definition as the release's `ExplicitBounds.primesInProof_5`
(`P/AbcPolynomialMethod/MultiPrimeLifting/SubringMembershipScale.lean`), restated here so this file needs only
Mathlib. -/
noncomputable def windowPrimes (J : ℝ) : Finset Nat.Primes :=
  ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).subtype Nat.Prime

/-- Primes in the window lie in `[J^10, 2 J^10]`. -/
theorem mem_windowPrimes_bounds {J : ℝ} {P : Nat.Primes} (hP : P ∈ windowPrimes J) :
    J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have h1 : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := by
    exact Finset.mem_subtype.1 hP
  have h2 : ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ (P : ℕ) ≤ ⌊2 * J ^ 10⌋₊ :=
    Finset.mem_Icc.1 (Finset.mem_filter.1 h1).1
  have h3 : 0 ≤ 2 * J ^ 10 := by
    have h4 : J ^ 10 = (J ^ 5) ^ 2 := by ring
    rw [h4]
    positivity
  refine ⟨Nat.ceil_le.1 h2.1, ?_⟩
  have h5 : ((P : ℕ) : ℝ) ≤ ((⌊2 * J ^ 10⌋₊ : ℕ) : ℝ) := by exact_mod_cast h2.2
  exact h5.trans (Nat.floor_le h3)

end AbsoluteShtuka.PrimeSelection
