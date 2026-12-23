import IntegerPoints.Prelude

/-!
# Scalar characters of spectral points over ℤ

Let `F` be a point of the asymptotic spectrum of tensors over `ℤ`: monotone under restriction by
integer matrices, multiplicative under `⊗`, additive under `⊕`, normalised on unit tensors.
Its *scalar character* is `χ n = F (n • ⟨1⟩)`, the value on the 1×…×1 tensor with entry `n`.
On scalars the axioms of `F` give exactly the fields of `ScalarCharacter`:

* `le_one`: `n • ⟨1⟩` is a restriction of `⟨1⟩` (scale one leg by `n`);
* `map_mul`: `(m • ⟨1⟩) ⊗ (n • ⟨1⟩) = (m * n) • ⟨1⟩`;
* `add_le`: `(m + n) • ⟨1⟩` is a restriction of `(m • ⟨1⟩) ⊕ (n • ⟨1⟩)` (contract every
  leg with `(1, 1)`), so `χ (m + n) ≤ χ m + χ n`;
* `map_zero`: the zero tensor has value `0`.

**Theorem (`classification`).** Either `χ` is `1` on every nonzero integer (then `F` is
monotone under restriction by *rational* matrices: a `ℚ`-point, the smooth end), or there is
exactly one prime `p` with `χ p < 1`, and `χ (p ^ k * m) = (χ p) ^ k` whenever `p ∤ m`
(an `ℓ`-adic point with scale `ε = χ p ∈ [0, 1)`; `ε = 0` is the rough, residue-field end).

So the integer spectrum is the rational one plus, for each prime, one new direction; the
arithmetic of `ℤ` can add nothing beyond one prime at a time. This is the general (any number
of legs) form of track 51's two-leg statement "one prime per point".
-/

namespace IntegerPoints

open Finset

/-- The scalar character of a spectral point over `ℤ`, axiomatised by what the point's
monotonicity, multiplicativity and additivity give on `1 × ⋯ × 1` tensors. -/
structure ScalarCharacter (χ : ℤ → ℝ) : Prop where
  map_zero : χ 0 = 0
  map_one : χ 1 = 1
  nonneg : ∀ n, 0 ≤ χ n
  le_one : ∀ n, χ n ≤ 1
  map_mul : ∀ m n, χ (m * n) = χ m * χ n
  add_le : ∀ m n, χ (m + n) ≤ χ m + χ n

variable {χ : ℤ → ℝ}

namespace ScalarCharacter

theorem map_pow (hχ : ScalarCharacter χ) (n : ℤ) (k : ℕ) : χ (n ^ k) = χ n ^ k := by
  induction k with
  | zero => simpa using hχ.map_one
  | succ k ih => rw [pow_succ, hχ.map_mul, ih, pow_succ]

theorem sum_le (hχ : ScalarCharacter χ) {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    χ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hχ.map_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (hχ.add_le _ _).trans (by linarith)

theorem map_neg_one (hχ : ScalarCharacter χ) : χ (-1) = 1 := by
  have h := hχ.map_mul (-1) (-1)
  norm_num [hχ.map_one] at h
  have h0 := hχ.nonneg (-1)
  nlinarith [h]

theorem map_neg (hχ : ScalarCharacter χ) (n : ℤ) : χ (-n) = χ n := by
  rw [show -n = -1 * n by ring, hχ.map_mul, hχ.map_neg_one, one_mul]

/-- Geometric growth beats linear growth: for `r > 1` some power exceeds `k + 1`. -/
theorem exists_lt_pow {r : ℝ} (hr : 1 < r) : ∃ k : ℕ, (k : ℝ) + 1 < r ^ k := by
  obtain ⟨δ, hδ0, rfl⟩ : ∃ δ : ℝ, 0 < δ ∧ r = 1 + δ := ⟨r - 1, by linarith, by ring⟩
  have key : ∀ k : ℕ, 1 + k * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hkk : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
        rcases Nat.eq_zero_or_pos k with h | h
        · simp [h]
        · have : (1 : ℝ) ≤ k := by exact_mod_cast h
          nlinarith
      have h1 : (1 + k * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2) * (1 + δ) ≤ (1 + δ) ^ k * (1 + δ) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have h3 : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) * δ ^ 3 := mul_nonneg hkk (pow_nonneg hδ0.le 3)
      have e : (1 + δ) ^ (k + 1) = (1 + δ) ^ k * (1 + δ) := pow_succ _ _
      rw [e]
      push_cast
      nlinarith [h1, h3]
  obtain ⟨k, hk⟩ := exists_nat_gt (1 + 2 / δ ^ 2)
  refine ⟨k, lt_of_lt_of_le ?_ (key k)⟩
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hk1 : (k : ℝ) - 1 > 2 / δ ^ 2 := by linarith
  have : ((k : ℝ) - 1) * δ ^ 2 > 2 := by
    have := mul_lt_mul_of_pos_right hk1 hδ2
    rwa [div_mul_cancel₀ _ hδ2.ne'] at this
  have hkpos : (0 : ℝ) < k := by
    have : (0 : ℝ) < 1 + 2 / δ ^ 2 := by positivity
    linarith
  nlinarith [mul_pos hkpos hδ0]

/-- **Ultrametric inequality.** A character bounded by `1` on `ℤ` is non-archimedean. -/
theorem add_le_max (hχ : ScalarCharacter χ) (m n : ℤ) : χ (m + n) ≤ max (χ m) (χ n) := by
  set M := max (χ m) (χ n)
  have hM0 : 0 ≤ M := le_max_of_le_left (hχ.nonneg m)
  -- `χ (m + n) ^ k ≤ (k + 1) * M ^ k` for every `k`
  have bound : ∀ k : ℕ, χ (m + n) ^ k ≤ ((k : ℝ) + 1) * M ^ k := by
    intro k
    rw [← hχ.map_pow, add_pow]
    refine (hχ.sum_le _ _).trans ?_
    have hterm : ∀ i ∈ range (k + 1),
        χ (m ^ i * n ^ (k - i) * (k.choose i : ℤ)) ≤ M ^ k := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [hχ.map_mul, hχ.map_mul, hχ.map_pow, hχ.map_pow]
      have h1 : χ m ^ i ≤ M ^ i := pow_le_pow_left₀ (hχ.nonneg m) (le_max_left _ _) i
      have h2 : χ n ^ (k - i) ≤ M ^ (k - i) := pow_le_pow_left₀ (hχ.nonneg n) (le_max_right _ _) _
      have h3 : χ (k.choose i : ℤ) ≤ 1 := hχ.le_one _
      have h4 : M ^ i * M ^ (k - i) = M ^ k := by rw [← pow_add, Nat.add_sub_cancel' hik]
      calc χ m ^ i * χ n ^ (k - i) * χ (k.choose i : ℤ)
          ≤ M ^ i * M ^ (k - i) * 1 := by
            apply mul_le_mul (mul_le_mul h1 h2 (pow_nonneg (hχ.nonneg n) _)
              (pow_nonneg hM0 _)) h3 (hχ.nonneg _) (by positivity)
        _ = M ^ k := by rw [mul_one, h4]
    calc ∑ i ∈ range (k + 1), χ (m ^ i * n ^ (k - i) * (k.choose i : ℤ))
        ≤ ∑ _i ∈ range (k + 1), M ^ k := sum_le_sum hterm
      _ = ((k : ℝ) + 1) * M ^ k := by simp
  by_contra hlt
  push Not at hlt
  rcases hM0.eq_or_lt with hM | hM
  · have := bound 1
    rw [← hM] at this hlt
    simp at this
    linarith
  · obtain ⟨k, hk⟩ := exists_lt_pow (r := χ (m + n) / M) ((one_lt_div hM).mpr hlt)
    have hb := bound k
    rw [div_pow] at hk
    have hMk : 0 < M ^ k := pow_pos hM k
    rw [lt_div_iff₀ hMk] at hk
    linarith

/-- **Classification of scalar characters.** Either `χ = 1` off zero (a rational point), or
exactly one prime `p` has `χ p < 1` and `χ (p ^ k * m) = (χ p) ^ k` for `p ∤ m`. -/
theorem classification (hχ : ScalarCharacter χ) :
    (∀ n : ℤ, n ≠ 0 → χ n = 1) ∨
    ∃ p : ℕ, p.Prime ∧ χ p < 1 ∧
      (∀ m : ℤ, ¬ (p : ℤ) ∣ m → χ m = 1) ∧
      ∀ (k : ℕ) (m : ℤ), ¬ (p : ℤ) ∣ m → χ ((p : ℤ) ^ k * m) = χ p ^ k := by
  classical
  by_cases hall : ∀ n : ℤ, n ≠ 0 → χ n = 1
  · exact Or.inl hall
  right
  push Not at hall
  obtain ⟨n, hn0, hn1⟩ := hall
  have hnlt : χ n < 1 := lt_of_le_of_ne (hχ.le_one n) hn1
  have hex : ∃ N : ℕ, 0 < N ∧ χ (N : ℤ) < 1 := by
    refine ⟨n.natAbs, Int.natAbs_pos.mpr hn0, ?_⟩
    rcases Int.natAbs_eq n with h | h
    · rw [← h]; exact hnlt
    · have : ((n.natAbs : ℕ) : ℤ) = -n := by omega
      rw [this, hχ.map_neg]; exact hnlt
  set p := Nat.find hex with hpdef
  have hpspec : 0 < p ∧ χ (p : ℤ) < 1 := Nat.find_spec hex
  have hpmin : ∀ N : ℕ, 0 < N → χ (N : ℤ) < 1 → p ≤ N := fun N h1 h2 => Nat.find_min' hex ⟨h1, h2⟩
  have hp1 : p ≠ 1 := by
    intro h; have := hpspec.2; rw [h] at this; simp [hχ.map_one] at this
  have hprime : p.Prime := by
    rw [Nat.prime_def]
    refine ⟨by have := hpspec.1; omega, fun a ha => ?_⟩
    obtain ⟨b, hb⟩ := ha
    have ha0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hb; omega)
    have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hb; omega)
    have hmul : χ (p : ℤ) = χ (a : ℤ) * χ (b : ℤ) := by rw [hb]; push_cast; exact hχ.map_mul _ _
    by_cases hA : χ (a : ℤ) < 1
    · right; exact le_antisymm (Nat.le_of_dvd hpspec.1 ⟨b, hb⟩) (hpmin a ha0 hA)
    · left
      have hA1 : χ (a : ℤ) = 1 := le_antisymm (hχ.le_one _) (not_lt.mp hA)
      have hB : χ (b : ℤ) < 1 := by
        have h := hpspec.2
        rw [hmul, hA1, one_mul] at h
        exact h
      have hbp : p ≤ b := hpmin b hb0 hB
      have hbdvd : b ≤ p := Nat.le_of_dvd hpspec.1 ⟨a, by rw [hb, Nat.mul_comm]⟩
      have hbeq : b = p := le_antisymm hbdvd hbp
      have h2 : a * p = 1 * p := by
        rw [hbeq] at hb
        rw [one_mul]
        exact hb.symm
      exact Nat.eq_of_mul_eq_mul_right hpspec.1 h2
  have hunit : ∀ m : ℤ, ¬ (p : ℤ) ∣ m → χ m = 1 := by
    intro m hm
    by_contra hne
    have hmlt : χ m < 1 := lt_of_le_of_ne (hχ.le_one m) hne
    have hcop : Nat.Coprime p m.natAbs :=
      (Nat.Prime.coprime_iff_not_dvd hprime).mpr (fun h => hm (Int.ofNat_dvd_left.mpr h))
    have hg : Int.gcd (p : ℤ) m = 1 := hcop
    have hbez := Int.gcd_eq_gcd_ab (p : ℤ) m
    rw [hg] at hbez
    have h1 : χ 1 ≤ max (χ ((p : ℤ) * Int.gcdA p m)) (χ (m * Int.gcdB p m)) := by
      have := hχ.add_le_max ((p : ℤ) * Int.gcdA p m) (m * Int.gcdB p m)
      rwa [← hbez] at this
    rw [hχ.map_one, hχ.map_mul, hχ.map_mul] at h1
    have hA := hχ.le_one (Int.gcdA p m)
    have hB := hχ.le_one (Int.gcdB p m)
    have hpa : χ (p : ℤ) * χ (Int.gcdA p m) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (hχ.nonneg _) hA) hpspec.2
    have hmb : χ m * χ (Int.gcdB p m) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (hχ.nonneg _) hB) hmlt
    have := max_lt hpa hmb
    linarith
  refine ⟨p, hprime, hpspec.2, hunit, fun k m hm => ?_⟩
  rw [hχ.map_mul, hχ.map_pow, hunit m hm, mul_one]

/-- The two ends of the `ℓ`-adic family are themselves characters: the residue (rough) end
`ε = 0` and the generic (smooth) end `ε = 1` restricted to units. Here: the `ε = 0` character
of a prime `p` is the indicator of `p ∤ n`, and it satisfies the axioms. -/
theorem residue_character (p : ℕ) (hp : p.Prime) :
    ScalarCharacter (fun n : ℤ => if (p : ℤ) ∣ n then 0 else 1) where
  map_zero := by simp
  map_one := by
    have : ¬ (p : ℤ) ∣ 1 := by
      rw [Int.ofNat_dvd_left]; simpa using hp.one_lt.ne'
    simp [this]
  nonneg n := by split_ifs <;> norm_num
  le_one n := by split_ifs <;> norm_num
  map_mul m n := by
    have hpz : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    by_cases hm : (p : ℤ) ∣ m
    · simp [hm, dvd_mul_of_dvd_left hm]
    · by_cases hn : (p : ℤ) ∣ n
      · simp [hn, dvd_mul_of_dvd_right hn]
      · have : ¬ (p : ℤ) ∣ m * n := fun h => (hpz.dvd_or_dvd h).elim hm hn
        simp [hm, hn, this]
  add_le m n := by
    by_cases hm : (p : ℤ) ∣ m
    · by_cases hn : (p : ℤ) ∣ n
      · simp [hm, hn, dvd_add hm hn]
      · split_ifs <;> norm_num
    · split_ifs <;> norm_num

end ScalarCharacter

end IntegerPoints
