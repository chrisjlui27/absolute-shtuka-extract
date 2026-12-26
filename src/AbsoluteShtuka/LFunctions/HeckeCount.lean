import Mathlib

/-!
# Counting good primes up to `√M`

The elementary prime count used by the Hecke-relation Petersson bound (`HeckeLower.lean`).
For `η > 0` there is `N` such that for `n ≥ N` and every `1 ≤ M ≤ 4n²`, the number of primes
`p ≤ n` with `p ∤ M` is at least `n^(1−η)`.

Inputs from Mathlib: Chebyshev's lower bound `ψ(n) ≥ n·log 2 − log(n+1)`, the trivial bound
`ψ(n) ≤ π(n)·log n`, and `2^ω(M) ≤ M`.
-/

namespace AbsoluteShtuka.LFunctions.HeckeCount

open Real Filter Asymptotics Finset
open scoped Chebyshev

/-- The primes `p ≤ n` that do not divide `M`. -/
def goodPrimes (n M : ℕ) : Finset ℕ := (Nat.primesLE n).filter (fun p => ¬ p ∣ M)

lemma mem_goodPrimes {n M p : ℕ} : p ∈ goodPrimes n M ↔ (p ≤ n ∧ p.Prime) ∧ ¬ p ∣ M := by
  simp [goodPrimes, Nat.mem_primesLE]

/-- The error terms are `o(x)`. -/
lemma aux_isLittleO {η : ℝ} (hη : 0 < η) :
    (fun x : ℝ => x ^ (1 - η) * log x + (log 4 * log x + 2 * log x ^ 2) / log 2 + log 2 + log x)
      =o[atTop] id := by
  have h1 : (fun x : ℝ => x ^ (1 - η) * log x) =o[atTop] id := by
    have := (isBigO_refl (fun x : ℝ => x ^ (1 - η)) atTop).mul_isLittleO (isLittleO_log_rpow_atTop hη)
    refine this.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp [← rpow_add hx]
  have h2 : (fun x : ℝ => (log 4 * log x + 2 * log x ^ 2) / log 2) =o[atTop] id := by
    have a := (isLittleO_log_id_atTop).const_mul_left (log 4)
    have b := (isLittleO_pow_log_id_atTop (n := 2)).const_mul_left 2
    have c := (a.add b).const_mul_left (1 / log 2)
    refine c.congr_left fun x => ?_
    show 1 / log 2 * (log 4 * log x + 2 * log x ^ 2) = _
    ring
  exact ((h1.add h2).add (isLittleO_const_id_atTop _)).add isLittleO_log_id_atTop

lemma eventually_main {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (n : ℝ) ^ (1 - η) * log n + (log 4 * log n + 2 * log n ^ 2) / log 2 + log 2 + log n ≤
      n * log 2 := by
  have h := (aux_isLittleO hη).def (show 0 < log 2 by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually h)
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  simp only [id, Real.norm_eq_abs, Nat.abs_cast] at this
  linarith [le_abs_self ((n : ℝ) ^ (1 - η) * log n + (log 4 * log n + 2 * log n ^ 2) / log 2 +
    log 2 + log n)]

/-- `ω(M) · log 2 ≤ log M`. -/
lemma card_primeFactors_mul_log_two_le {M : ℕ} (hM : M ≠ 0) :
    (M.primeFactors.card : ℝ) * log 2 ≤ log M := by
  have h1 : 2 ^ M.primeFactors.card ≤ ∏ p ∈ M.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h2 : ∏ p ∈ M.primeFactors, p ≤ M :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hM) (Nat.prod_primeFactors_dvd M)
  have h3 : ((2 : ℕ) : ℝ) ^ M.primeFactors.card ≤ (M : ℝ) := by exact_mod_cast h1.trans h2
  have := log_le_log (by positivity) h3
  rwa [log_pow, Nat.cast_ofNat] at this

/-- `π(n) − ω(M) ≤ #(primes ≤ n not dividing M)`. -/
lemma primeCounting_sub_le_card (n M : ℕ) (hM : M ≠ 0) :
    (Nat.primeCounting n : ℝ) - M.primeFactors.card ≤ (goodPrimes n M).card := by
  have hsub : Nat.primesLE n ⊆ goodPrimes n M ∪ M.primeFactors := by
    intro p hp
    have hp' := Nat.mem_primesLE.mp hp
    by_cases hd : p ∣ M
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp'.2, hd, hM⟩)
    · exact Finset.mem_union_left _ (mem_goodPrimes.mpr ⟨hp', hd⟩)
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Nat.primesLE_card_eq_primeCounting] at h
  have : (Nat.primeCounting n : ℝ) ≤ (goodPrimes n M).card + M.primeFactors.card := by
    exact_mod_cast h
  linarith

/-- **Good primes up to `n`.** For `η > 0` there is `N ≥ 2` such that for every `n ≥ N` and every
`1 ≤ M ≤ 4n²`, at least `n^(1−η)` primes `p ≤ n` do not divide `M`. -/
theorem goodPrimes_lower {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n M : ℕ, N ≤ n → M ≠ 0 → M ≤ 4 * n ^ 2 →
      (n : ℝ) ^ (1 - η) ≤ (goodPrimes n M).card := by
  obtain ⟨N, hN⟩ := eventually_main hη
  refine ⟨max N 2, le_max_right _ _, fun n M hn hM hM4 => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hmain := hN n ((le_max_left _ _).trans hn)
  have hlogn : 0 < log n := log_pos (by linarith)
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  -- Chebyshev
  have hpsi := (Chebyshev.psi_ge n).trans (Chebyshev.psi_le_primeCounting_mul_log n)
  -- log (n+1) ≤ log 2 + log n
  have hlog1 : log ((n : ℝ) + 1) ≤ log 2 + log n := by
    rw [← log_mul (by norm_num) (by linarith)]
    exact log_le_log (by linarith) (by linarith)
  -- ω(M) ≤ log M / log 2 ≤ (log 4 + 2 log n) / log 2
  have hω := card_primeFactors_mul_log_two_le hM
  have hlogM : log (M : ℝ) ≤ log 4 + 2 * log n := by
    have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
    have : (M : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by exact_mod_cast hM4
    calc log (M : ℝ) ≤ log (4 * (n : ℝ) ^ 2) := log_le_log hMpos this
      _ = log 4 + 2 * log n := by
        rw [log_mul (by norm_num) (by positivity), log_pow]; push_cast; ring
  have hωle : (M.primeFactors.card : ℝ) ≤ (log 4 + 2 * log n) / log 2 := by
    rw [le_div_iff₀ hlog2]; linarith
  have hcard := primeCounting_sub_le_card n M hM
  -- multiply through by log n
  have key : (n : ℝ) ^ (1 - η) * log n ≤ (goodPrimes n M).card * log n := by
    have e1 : ((Nat.primeCounting n : ℝ) - M.primeFactors.card) * log n ≤
        (goodPrimes n M).card * log n := mul_le_mul_of_nonneg_right hcard hlogn.le
    have e2 : (M.primeFactors.card : ℝ) * log n ≤ (log 4 + 2 * log n) / log 2 * log n :=
      mul_le_mul_of_nonneg_right hωle hlogn.le
    have e3 : (log 4 + 2 * log n) / log 2 * log n = (log 4 * log n + 2 * log n ^ 2) / log 2 := by
      ring
    nlinarith
  exact le_of_mul_le_mul_right key hlogn

/-- **Uniform form.** For `0 < ε ≤ 1/4` there is `K` with
`M^(1/2−ε) ≤ K · max(1, #{p ≤ √M prime, p ∤ M})` for every `M ≥ 1`. -/
theorem rpow_le_goodPrimes {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, 1 ≤ M →
      (M : ℝ) ^ (1 / 2 - ε) ≤ K * max 1 ((goodPrimes (Nat.sqrt M) M).card : ℝ) := by
  obtain ⟨N, hN2, hN⟩ := goodPrimes_lower (η := 2 * ε) (by linarith)
  refine ⟨2 * (N : ℝ) ^ 2, by positivity, fun M hM => ?_⟩
  set n := Nat.sqrt M with hn_def
  have hlt : M < (n + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt M; rw [pow_two]; exact this
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hmax1 : (1 : ℝ) ≤ max 1 ((goodPrimes n M).card : ℝ) := le_max_left _ _
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  by_cases hn : N ≤ n
  · have hn1 : 1 ≤ n := by omega
    have hM4 : M ≤ 4 * n ^ 2 := by nlinarith [hlt]
    have hc := hN n M hn (by omega) hM4
    have e1 : (M : ℝ) ^ (1 / 2 - ε) ≤ ((4 : ℝ) * (n : ℝ) ^ 2) ^ (1 / 2 - ε) :=
      rpow_le_rpow (by positivity) (by exact_mod_cast hM4) (by linarith)
    have e2 : ((4 : ℝ) * (n : ℝ) ^ 2) ^ (1 / 2 - ε) = (4 : ℝ) ^ (1 / 2 - ε) * (n : ℝ) ^ (1 - 2 * ε) := by
      rw [mul_rpow (by norm_num) (by positivity), ← rpow_natCast, ← rpow_mul (by positivity)]
      congr 2; push_cast; ring
    have e3 : (4 : ℝ) ^ (1 / 2 - ε) ≤ 2 := by
      calc (4 : ℝ) ^ (1 / 2 - ε) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
            rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
    have hcard : ((goodPrimes n M).card : ℝ) ≤ max 1 ((goodPrimes n M).card : ℝ) := le_max_right _ _
    have hpow : 0 ≤ (n : ℝ) ^ (1 - 2 * ε) := rpow_nonneg (by positivity) _
    rw [e2] at e1
    calc (M : ℝ) ^ (1 / 2 - ε) ≤ 2 * (n : ℝ) ^ (1 - 2 * ε) := by nlinarith
      _ ≤ 2 * (goodPrimes n M).card := by linarith
      _ ≤ 2 * (N : ℝ) ^ 2 * max 1 ((goodPrimes n M).card : ℝ) := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hN1 (zero_le_one.trans hmax1)]
  · push Not at hn
    have hMN : M ≤ N ^ 2 := by nlinarith
    have e1 : (M : ℝ) ^ (1 / 2 - ε) ≤ (M : ℝ) := by
      calc (M : ℝ) ^ (1 / 2 - ε) ≤ (M : ℝ) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hMr (by linarith)
        _ = M := rpow_one _
    have : (M : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hMN
    nlinarith

end AbsoluteShtuka.LFunctions.HeckeCount
