import Mathlib
import AdelesModPrimes.AffineCarry

/-!
# CarrySupport: where the carries of a + b = c sit (round 3)

`AffineCarry.carries ℓ a b = #{i ∈ [1, log_ℓ c] | ℓ^i ≤ a % ℓ^i + b % ℓ^i}` (c = b + a).
Position `i` means "carry out of the lowest `i` digits".

* `carry_iff_mod_lt`: carry at position `i` ⟺ `c mod ℓ^i < a mod ℓ^i`.
* `no_carry_of_dvd_left/right`: `ℓ^i ∣ a` or `ℓ^i ∣ b` ⇒ no carry at `i`.
  Hence no carry at positions `≤ max(v_ℓ a, v_ℓ b)`, and
  `carries_le_log_sub_left/right`: carries ≤ log_ℓ c − v.
* `carry_of_dvd_sum`: `ℓ^i ∣ c`, `ℓ^i ∤ a` ⇒ carry at `i` (forced block at ℓ ∣ c).
* `carries_eq_zero_of_small_partner`: `ℓ^v ∣ b`, `a < ℓ^v` ⇒ no carry at ℓ at all.
* `carries_eq_zero_iff`: carries = 0 ⟺ `a mod ℓ^i ≤ c mod ℓ^i` for all `i` (Lucas form).
* `initRun`: length of the initial run of carries; `v_ℓ(c) ≤ initRun ≤ carries` (ℓ ∤ a).
* `excess_le_depth`: log c − log rad c ≤ Σ_{ℓ∣c} (initRun_ℓ − 1) log ℓ (gcd(a,c)=1);
  `excess_eq_sum`: log c − log rad c = Σ_{ℓ∣c} (v_ℓ c − 1) log ℓ (the depth beyond the first carry).
* `sigma_left_le`: Σ_{ℓ∣a} carries_ℓ log ℓ ≤ ω(a)·log c − log a.
-/

namespace CarrySupport

open Finset AffineCarry

/-! ## Position-by-position facts (modulus `m = ℓ^i`, any `m > 0`) -/

/-- A carry out of the low digits modulo `m` happens iff `c mod m < a mod m`. -/
theorem carry_iff_mod_lt {m : ℕ} (hm : 0 < m) (a b : ℕ) :
    m ≤ a % m + b % m ↔ (b + a) % m < a % m := by
  have ha := Nat.mod_lt a hm
  have hb := Nat.mod_lt b hm
  have hs : (b + a) % m = (a % m + b % m) % m := by rw [add_comm, Nat.add_mod]
  rw [hs]
  constructor
  · intro h
    have : (a % m + b % m) % m = a % m + b % m - m := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [this]; omega
  · intro h
    by_contra h'
    rw [not_le] at h'
    rw [Nat.mod_eq_of_lt h'] at h; omega

theorem no_carry_of_dvd_left {m a : ℕ} (hm : 0 < m) (h : m ∣ a) (b : ℕ) :
    ¬ m ≤ a % m + b % m := by
  rw [Nat.eq_zero_of_dvd_of_lt (Nat.dvd_mod_iff dvd_rfl |>.2 h) (Nat.mod_lt a hm)]
  have := Nat.mod_lt b hm; omega

theorem no_carry_of_dvd_right {m b : ℕ} (hm : 0 < m) (h : m ∣ b) (a : ℕ) :
    ¬ m ≤ a % m + b % m := by
  rw [add_comm]; exact no_carry_of_dvd_left hm h a

/-- Forced carry: if `m ∣ c = b + a` but `m ∤ a`, the low digits carry. -/
theorem carry_of_dvd_sum {m a b : ℕ} (hm : 0 < m) (hc : m ∣ b + a) (ha : ¬ m ∣ a) :
    m ≤ a % m + b % m := by
  have h0 : (a % m + b % m) % m = 0 := by
    rw [← Nat.add_mod, add_comm]; exact Nat.eq_zero_of_dvd_of_lt
      ((Nat.dvd_mod_iff dvd_rfl).2 hc) (Nat.mod_lt _ hm)
  have hpos : 0 < a % m := Nat.pos_of_ne_zero (fun h => ha (Nat.dvd_of_mod_eq_zero h))
  exact Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h0)

/-- Small partner: if `ℓ^v ∣ b` and `a < ℓ^v`, there is no carry at any position. -/
theorem no_carry_small_partner {ℓ v i a b : ℕ} (hℓ : 0 < ℓ) (hb : ℓ ^ v ∣ b) (ha : a < ℓ ^ v) :
    ¬ ℓ ^ i ≤ a % ℓ ^ i + b % ℓ ^ i := by
  have hpi : 0 < ℓ ^ i := pow_pos hℓ i
  rcases le_or_gt i v with hiv | hvi
  · exact no_carry_of_dvd_right hpi ((Nat.pow_dvd_pow ℓ hiv).trans hb) a
  · have hdv : ℓ ^ v ∣ ℓ ^ i := Nat.pow_dvd_pow ℓ hvi.le
    obtain ⟨k, hk⟩ : ℓ ^ v ∣ b % ℓ ^ i := (Nat.dvd_mod_iff hdv).2 hb
    obtain ⟨t, ht⟩ := hdv
    have hlt : b % ℓ ^ i < ℓ ^ i := Nat.mod_lt b hpi
    have hpv : 0 < ℓ ^ v := pow_pos hℓ v
    rw [hk, ht] at hlt
    have hkt : k < t := Nat.lt_of_mul_lt_mul_left hlt
    have hb' : b % ℓ ^ i + ℓ ^ v ≤ ℓ ^ i := by
      rw [hk, ht]; nlinarith
    have : a % ℓ ^ i ≤ a := Nat.mod_le a _
    omega

/-! ## Consequences for the carry count -/

/-- carries = 0 when the partner is smaller than the prime power dividing `b`. -/
theorem carries_eq_zero_of_small_partner {ℓ v a b : ℕ} (hℓ : 0 < ℓ) (hb : ℓ ^ v ∣ b)
    (ha : a < ℓ ^ v) : carries ℓ a b = 0 := by
  unfold carries
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _; exact no_carry_small_partner hℓ hb ha

/-- No carry at positions `≤ v` when `ℓ^v ∣ a`: carries ≤ log_ℓ c − v. -/
theorem carries_le_log_sub_left {ℓ v a b : ℕ} (hℓ : 0 < ℓ) (ha : ℓ ^ v ∣ a) :
    carries ℓ a b ≤ Nat.log ℓ (b + a) - v := by
  unfold carries
  calc _ ≤ (Ico (v + 1) (Nat.log ℓ (b + a) + 1)).card := by
        apply Finset.card_le_card
        intro i hi
        rw [Finset.mem_filter, Finset.mem_Ico] at hi
        rw [Finset.mem_Ico]
        refine ⟨?_, hi.1.2⟩
        by_contra h
        exact no_carry_of_dvd_left (pow_pos hℓ i) ((Nat.pow_dvd_pow ℓ (by omega)).trans ha) b hi.2
    _ = _ := by rw [Nat.card_Ico]; omega

theorem carries_le_log_sub_right {ℓ v a b : ℕ} (hℓ : ℓ.Prime) (hb : ℓ ^ v ∣ b) :
    carries ℓ a b ≤ Nat.log ℓ (b + a) - v := by
  rw [carries_comm hℓ, add_comm]; exact carries_le_log_sub_left hℓ.pos hb

/-- Lucas form: no carries at ℓ ⟺ `a mod ℓ^i ≤ c mod ℓ^i` at every position. -/
theorem carries_eq_zero_iff {ℓ : ℕ} (hℓ : 0 < ℓ) (a b : ℕ) :
    carries ℓ a b = 0 ↔
      ∀ i ∈ Ico 1 (Nat.log ℓ (b + a) + 1), a % ℓ ^ i ≤ (b + a) % ℓ ^ i := by
  unfold carries
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine forall₂_congr (fun i _ => ?_)
  rw [carry_iff_mod_lt (pow_pos hℓ i), not_lt]

/-- The forced block: at ℓ ∣ c with ℓ ∤ a, every position `1 ≤ i ≤ v_ℓ(c)` carries. -/
theorem carry_of_le_val {ℓ a b i : ℕ} (hℓ : ℓ.Prime) (ha : ¬ ℓ ∣ a) (hi1 : 1 ≤ i)
    (hiv : i ≤ (b + a).factorization ℓ) : ℓ ^ i ≤ a % ℓ ^ i + b % ℓ ^ i := by
  apply carry_of_dvd_sum (pow_pos hℓ.pos i)
  · exact (Nat.pow_dvd_pow ℓ hiv).trans (Nat.ordProj_dvd _ _)
  · intro h; exact ha ((dvd_pow_self ℓ (by omega)).trans h)

/-- Length of the initial run of carries (carry depth from position 1). -/
def initRun (ℓ a b : ℕ) : ℕ :=
  #{i ∈ Ico 1 (Nat.log ℓ (b + a) + 1) | ∀ j ∈ Ico 1 (i + 1), ℓ ^ j ≤ a % ℓ ^ j + b % ℓ ^ j}

theorem initRun_le_carries (ℓ a b : ℕ) : initRun ℓ a b ≤ carries ℓ a b := by
  unfold initRun carries
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨hi.1, hi.2 i ?_⟩
  have := (Finset.mem_Ico.1 hi.1).1
  rw [Finset.mem_Ico]; omega

theorem val_le_log {ℓ c : ℕ} (hℓ : ℓ.Prime) (hc : c ≠ 0) : c.factorization ℓ ≤ Nat.log ℓ c :=
  Nat.le_log_of_pow_le hℓ.one_lt (Nat.ordProj_le ℓ hc)

/-- At ℓ ∣ c with ℓ ∤ a the carry depth is at least v_ℓ(c). -/
theorem val_le_initRun {ℓ a b : ℕ} (hℓ : ℓ.Prime) (ha : ¬ ℓ ∣ a) (hc : b + a ≠ 0) :
    (b + a).factorization ℓ ≤ initRun ℓ a b := by
  unfold initRun
  have hL := val_le_log hℓ hc
  calc (b + a).factorization ℓ = (Ico 1 ((b + a).factorization ℓ + 1)).card := by
        rw [Nat.card_Ico]; omega
    _ ≤ _ := by
        apply Finset.card_le_card
        intro i hi
        rw [Finset.mem_Ico] at hi
        rw [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨hi.1, by omega⟩, fun j hj => ?_⟩
        rw [Finset.mem_Ico] at hj
        exact carry_of_le_val hℓ ha hj.1 (by omega)

/-! ## The excess log c − log rad c as carry depth -/

/-- Exact: log c − log rad c = Σ_{ℓ ∣ c} (v_ℓ c − 1) log ℓ (depth beyond the first carry). -/
theorem excess_eq_sum (c : ℕ) :
    Real.log c - ∑ ℓ ∈ c.primeFactors, Real.log ℓ =
      ∑ ℓ ∈ c.primeFactors, ((c.factorization ℓ : ℝ) - 1) * Real.log ℓ := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- log c − log rad c ≤ Σ_{ℓ∣c} (initRun_ℓ − 1)·log ℓ, given gcd(a, c) = 1. -/
theorem excess_le_depth {a b : ℕ} (hc : b + a ≠ 0) (hcop : Nat.Coprime (b + a) a) :
    Real.log (b + a : ℕ) - ∑ ℓ ∈ (b + a).primeFactors, Real.log ℓ ≤
      ∑ ℓ ∈ (b + a).primeFactors, ((initRun ℓ a b : ℝ) - 1) * Real.log ℓ := by
  rw [excess_eq_sum]
  refine Finset.sum_le_sum (fun ℓ hℓ => ?_)
  have hp := Nat.prime_of_mem_primeFactors hℓ
  have hdc := Nat.dvd_of_mem_primeFactors hℓ
  have ha : ¬ ℓ ∣ a := fun h => hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop hdc h)
  have := val_le_initRun hp ha hc
  have hlog : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  apply mul_le_mul_of_nonneg_right _ hlog
  have : ((b + a).factorization ℓ : ℝ) ≤ initRun ℓ a b := by exact_mod_cast this
  linarith

/-! ## The surplus functional σ at ℓ ∣ a -/

/-- σ_a := Σ_{ℓ ∣ a} carries_ℓ·log ℓ ≤ ω(a)·log c − log a. -/
theorem sigma_left_le {a b : ℕ} (ha : 0 < a) :
    ∑ ℓ ∈ a.primeFactors, (carries ℓ a b : ℝ) * Real.log ℓ ≤
      a.primeFactors.card * Real.log (b + a : ℕ) - Real.log a := by
  have hc : 0 < b + a := by omega
  have hlogA : Real.log a = ∑ ℓ ∈ a.primeFactors, (a.factorization ℓ : ℝ) * Real.log ℓ := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  rw [hlogA, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun ℓ hℓ => ?_)
  have hp := Nat.prime_of_mem_primeFactors hℓ
  have h1 := carries_le_log_sub_left (b := b) hp.pos (Nat.ordProj_dvd a ℓ)
  have hv : a.factorization ℓ ≤ Nat.log ℓ (b + a) :=
    (val_le_log hp ha.ne').trans (Nat.log_mono_right (by omega))
  have hlog : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hpow : ((ℓ ^ Nat.log ℓ (b + a) : ℕ) : ℝ) ≤ ((b + a : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self ℓ hc.ne'
  have hL : (Nat.log ℓ (b + a) : ℝ) * Real.log ℓ ≤ Real.log (b + a : ℕ) := by
    calc (Nat.log ℓ (b + a) : ℝ) * Real.log ℓ = Real.log ((ℓ ^ Nat.log ℓ (b + a) : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow]
      _ ≤ _ := Real.log_le_log (by exact_mod_cast pow_pos hp.pos _) hpow
  have h1' : (carries ℓ a b : ℝ) ≤ (Nat.log ℓ (b + a) : ℝ) - a.factorization ℓ := by
    rw [← Nat.cast_sub hv]; exact_mod_cast h1
  nlinarith

end CarrySupport

#print axioms CarrySupport.carry_iff_mod_lt
#print axioms CarrySupport.no_carry_of_dvd_left
#print axioms CarrySupport.carry_of_dvd_sum
#print axioms CarrySupport.no_carry_small_partner
#print axioms CarrySupport.carries_eq_zero_of_small_partner
#print axioms CarrySupport.carries_le_log_sub_left
#print axioms CarrySupport.carries_le_log_sub_right
#print axioms CarrySupport.carries_eq_zero_iff
#print axioms CarrySupport.carry_of_le_val
#print axioms CarrySupport.val_le_initRun
#print axioms CarrySupport.initRun_le_carries
#print axioms CarrySupport.excess_eq_sum
#print axioms CarrySupport.excess_le_depth
#print axioms CarrySupport.sigma_left_le
