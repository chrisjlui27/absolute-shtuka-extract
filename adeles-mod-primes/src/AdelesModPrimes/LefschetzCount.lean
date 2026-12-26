import Mathlib

/-!
# LefschetzCount: small facts about S-unit counts (round 2, slug lefschetz-count)

* `no_solution_without_two`: if a, b, c are odd, a + b ≠ c (so N(S) = 0 whenever 2 ∉ S).
* `three_pow_add_one`: 3^k + 1 = 2^m ⇒ (k,m) ∈ {(0,1),(1,2)}.
* `two_pow_add_one`: 2^m + 1 = 3^k ⇒ (m,k) ∈ {(1,1),(3,2)}  (also m = 0 impossible).
Together: the coprime triples a+b=c with abc a {2,3}-unit are exactly
1+1=2, 1+2=3, 1+3=4, 1+8=9 (one of a,b,c is 1 since three pairwise coprime numbers
supported on two primes must include 1; that reduction is stated on paper).
-/

namespace LefschetzCount

theorem no_solution_without_two (a b c : ℕ) (ha : Odd a) (hb : Odd b) (hc : Odd c) :
    a + b ≠ c := by
  intro h
  have : Even (a + b) := Odd.add_odd ha hb
  rw [h] at this
  exact (Nat.not_even_iff_odd.mpr hc) this

lemma three_pow_mod_eight (k : ℕ) : 3 ^ k % 8 = 1 ∨ 3 ^ k % 8 = 3 := by
  induction k with
  | zero => left; rfl
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> simp

lemma two_pow_mod_eight {m : ℕ} (hm : 3 ≤ m) : 2 ^ m % 8 = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add]; simp

theorem three_pow_add_one (k m : ℕ) (h : 3 ^ k + 1 = 2 ^ m) :
    (k = 0 ∧ m = 1) ∨ (k = 1 ∧ m = 2) := by
  have hm : m < 3 := by
    by_contra hc
    have h8 := two_pow_mod_eight (m := m) (by omega)
    rw [← h] at h8
    rcases three_pow_mod_eight k with h3 | h3 <;> omega
  interval_cases m
  · -- 3^k + 1 = 1 impossible
    have := Nat.one_le_pow k 3 (by norm_num); simp at h
  · left; refine ⟨?_, rfl⟩
    simpa using h
  · right; refine ⟨?_, rfl⟩
    have : 3 ^ k = 3 ^ 1 := by simpa using h
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) this

lemma nine_pow_mod_eight (j : ℕ) : 9 ^ j % 8 = 1 := by
  induction j with
  | zero => rfl
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]

theorem two_pow_add_one (m k : ℕ) (h : 2 ^ m + 1 = 3 ^ k) :
    (m = 1 ∧ k = 1) ∨ (m = 3 ∧ k = 2) := by
  rcases Nat.lt_or_ge m 3 with hm | hm
  · interval_cases m
    · -- 2 = 3^k
      exfalso
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [← two_mul, pow_mul] at h; norm_num at h
        have := nine_pow_mod_eight j; omega
      · rw [show (3:ℕ) ^ (2 * j + 1) = 9 ^ j * 3 by rw [pow_succ, pow_mul]; norm_num] at h; norm_num at h; omega
    · left; refine ⟨rfl, ?_⟩
      have : 3 ^ k = 3 ^ 1 := by simpa using h.symm
      exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) this
    · exfalso
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [← two_mul, pow_mul] at h; norm_num at h
        have := nine_pow_mod_eight j; omega
      · rw [show (3:ℕ) ^ (2 * j + 1) = 9 ^ j * 3 by rw [pow_succ, pow_mul]; norm_num] at h; norm_num at h
        have := nine_pow_mod_eight j; omega
  · have h8 := two_pow_mod_eight hm
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · -- k = 2j, 2^m = (3^j - 1)(3^j + 1)
      have hj1 : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
      have hfac : 2 ^ m = (3 ^ j - 1) * (3 ^ j + 1) := by
        have : 3 ^ (j + j) = 3 ^ j * 3 ^ j := pow_add _ _ _
        zify [hj1] at h this ⊢
        nlinarith
      have hdvd : 3 ^ j + 1 ∣ 2 ^ m := ⟨3 ^ j - 1, by rw [hfac]; ring⟩
      obtain ⟨u, -, hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
      rcases three_pow_add_one j u hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp at h
      · right; refine ⟨?_, rfl⟩
        have : 2 ^ m = 2 ^ 3 := by norm_num at h ⊢; omega
        exact Nat.pow_right_injective (le_refl 2) this
    · exfalso
      rw [show (3:ℕ) ^ (2 * j + 1) = 9 ^ j * 3 by rw [pow_succ, pow_mul]; norm_num] at h; norm_num at h
      have := nine_pow_mod_eight j; omega

/-- All {2,3}-unit triples with 1 as a summand or as the sum's partner: |2^m − 3^k| = 1. -/
theorem two_three_catalan (m k : ℕ) (h : 2 ^ m + 1 = 3 ^ k ∨ 3 ^ k + 1 = 2 ^ m) :
    (m, k) ∈ ({(1, 1), (3, 2), (1, 0), (2, 1)} : Finset (ℕ × ℕ)) := by
  rcases h with h | h
  · rcases two_pow_add_one m k h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rcases three_pow_add_one k m h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

end LefschetzCount

#print axioms LefschetzCount.no_solution_without_two
#print axioms LefschetzCount.two_three_catalan
