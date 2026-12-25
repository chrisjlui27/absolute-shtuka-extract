/-
Wording decision (1) of the Dec 25 Definition: is the power-map clause *exact* or *priced per L*?

The two wordings are about different layers.

* The carries are exactly natural for power maps: that is `PowerMapClause` (PR 37), a statement about
  Frobenius lifts (`δ(t) = 0`) and the Wieferich depth `e_P(x^L) = e_P(x) + v_P(L)`.
* The inequality the Definition proves is natural for `t ↦ t^L` only at a price that grows with `L`.

This file shows why the price cannot be dropped by the Definition: an L-uniform form of the priced
clause is the first-order "all primes" inequality, and that inequality, applied to the single triple
`1 + 1 = 2`, already says there are only finitely many base-2 Wieferich primes
(`2^(P-1) ≡ 1 mod P²`). That finiteness is open, and the standard heuristic predicts infinitely many
(about `log log x` up to `x`).

* `perL_uniform_imp_allPrimes`: the per-L clause with a constant independent of `L` implies the
  all-primes clause (take `L = ∏ (P - 1)` and Fermat's little theorem).
* `allPrimes_imp_wieferich_finite`: the all-primes clause implies finitely many base-2 Wieferich
  primes.
-/
import Mathlib

noncomputable section

namespace DefinitionWordings.UniformPowerMap

open Real Finset

/-- Radical: product of the distinct prime factors. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- First-order Wieferich order of `a/c` at `P`: `v_P(c^(P-1) - a^(P-1)) - 1` (natural
subtraction; it is `0` at primes where the carry does not vanish). -/
def depth (P a c : ℕ) : ℕ := multiplicity P (c ^ (P - 1) - a ^ (P - 1)) - 1

/-- A coprime triple `a + b = c` of positive integers. -/
def IsTriple (a b c : ℕ) : Prop := 0 < a ∧ 0 < b ∧ a + b = c ∧ Nat.Coprime a b

/-- The **priced power-map clause at `L`**, constant `C`: the first-order Wieferich gain at every
prime `P ∤ abc` with `P ∣ c^L - a^L` (i.e. `ord_P(a/c) ∣ L`) is paid for by the radical.
Theorem A of the second-order Wieferich memo derives this from the compiled `abc_wieferich`
(PR 33) with a constant `C(L, ε)`. -/
def PerLClause (ε C : ℝ) (L : ℕ) : Prop :=
  ∀ a b c : ℕ, IsTriple a b c → ∀ S : Finset ℕ,
    (∀ P ∈ S, P.Prime ∧ ¬ P ∣ a * b * c ∧ P ∣ c ^ L - a ^ L) →
    (1 - ε) * log c + ∑ P ∈ S, (depth P a c : ℝ) * log P ≤ log (rad (a * b * c)) + C

/-- The **all-primes clause**: the same inequality summed over any finite set of primes `P ∤ abc`. -/
def AllPrimesClause (ε C : ℝ) : Prop :=
  ∀ a b c : ℕ, IsTriple a b c → ∀ S : Finset ℕ,
    (∀ P ∈ S, P.Prime ∧ ¬ P ∣ a * b * c) →
    (1 - ε) * log c + ∑ P ∈ S, (depth P a c : ℝ) * log P ≤ log (rad (a * b * c)) + C

/-- Fermat in the form needed: for a prime `P ∤ ac` and `(P - 1) ∣ L`, `P ∣ c^L - a^L`. -/
theorem prime_dvd_pow_sub_pow {P a c L : ℕ} (hP : P.Prime) (ha : ¬ P ∣ a) (hc : ¬ P ∣ c)
    (hL : (P - 1) ∣ L) (hac : a ≤ c) : P ∣ c ^ L - a ^ L := by
  have := Fact.mk hP
  obtain ⟨k, rfl⟩ := hL
  have hle : a ^ ((P - 1) * k) ≤ c ^ ((P - 1) * k) := Nat.pow_le_pow_left hac _
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, pow_mul, pow_mul,
    ZMod.pow_card_sub_one_eq_one (by rwa [ne_eq, ZMod.natCast_eq_zero_iff]),
    ZMod.pow_card_sub_one_eq_one (by rwa [ne_eq, ZMod.natCast_eq_zero_iff]), sub_self]

/-- **An L-uniform price is the all-primes clause.** If the per-L clause holds for every `L` with
one constant `C`, the all-primes clause holds with the same constant. -/
theorem perL_uniform_imp_allPrimes {ε C : ℝ} (h : ∀ L, PerLClause ε C L) :
    AllPrimesClause ε C := by
  intro a b c hT S hS
  refine h (∏ P ∈ S, (P - 1)) a b c hT S fun P hP => ⟨(hS P hP).1, (hS P hP).2, ?_⟩
  obtain ⟨hp, hndvd⟩ := hS P hP
  obtain ⟨ha, hb, rfl, -⟩ := hT
  exact prime_dvd_pow_sub_pow hp (fun d => hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _))
    (fun d => hndvd (dvd_mul_of_dvd_right d _)) (dvd_prod_of_mem _ hP) (Nat.le_add_right _ _)

/-- Base-2 Wieferich primes. -/
def Wieferich2 : Set ℕ := {P | P.Prime ∧ P ^ 2 ∣ 2 ^ (P - 1) - 1}

theorem wieferich_ne_two {P : ℕ} (hP : P ∈ Wieferich2) : P ≠ 2 := by
  rintro rfl
  have := hP.2
  norm_num at this

theorem one_le_depth {P : ℕ} (hP : P ∈ Wieferich2) : 1 ≤ depth P 1 2 := by
  obtain ⟨hp, hdvd⟩ := hP
  have := Fact.mk hp
  have hpos : 2 ^ (P - 1) - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ (P - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (P - 1) := Nat.pow_le_pow_right (by norm_num) (by have := hp.two_le; omega)
    omega
  have h2 : 2 ≤ multiplicity P (2 ^ (P - 1) - 1) := (multiplicity_dvd_iff_le hpos).1 hdvd
  simp only [depth, one_pow]
  omega

/-- **The all-primes clause forces finitely many base-2 Wieferich primes.** Apply it to the triple
`1 + 1 = 2` and any finite set of Wieferich primes: each contributes at least `log P ≥ log 3`, and
the right side is a constant. -/
theorem allPrimes_imp_wieferich_finite {ε C : ℝ} (h : AllPrimesClause ε C) :
    Wieferich2.Finite := by
  by_contra hinf
  have hT : IsTriple 1 1 2 := ⟨one_pos, one_pos, rfl, Nat.coprime_one_left 1⟩
  -- the bound on any finite set of Wieferich primes
  have bound : ∀ S : Finset ℕ, ↑S ⊆ Wieferich2 →
      (S.card : ℝ) * log 3 ≤ log (rad 2) + C - (1 - ε) * log 2 := by
    intro S hS
    have hS' : ∀ P ∈ S, P.Prime ∧ ¬ P ∣ 1 * 1 * 2 := fun P hP => by
      refine ⟨(hS hP).1, fun d => wieferich_ne_two (hS hP) ?_⟩
      simpa using (Nat.prime_dvd_prime_iff_eq (hS hP).1 Nat.prime_two).1 (by simpa using d)
    have key := h 1 1 2 hT S hS'
    have lower : (S.card : ℝ) * log 3 ≤ ∑ P ∈ S, (depth P 1 2 : ℝ) * log P := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun P hP => ?_
      have hp := (hS hP).1
      have h3 : (3 : ℝ) ≤ P := by
        have := hp.two_le; have := wieferich_ne_two (hS hP)
        exact_mod_cast (show 3 ≤ P by omega)
      have hlog : log 3 ≤ log P := log_le_log (by norm_num) h3
      have hd : (1 : ℝ) ≤ depth P 1 2 := by exact_mod_cast one_le_depth (hS hP)
      have : 0 ≤ log P := le_trans (log_nonneg (by norm_num)) hlog
      calc log 3 = 1 * log 3 := (one_mul _).symm
        _ ≤ (depth P 1 2 : ℝ) * log P := mul_le_mul hd hlog (log_nonneg (by norm_num)) (by linarith)
    push_cast at key
    linarith
  set K := log (rad 2) + C - (1 - ε) * log 2
  obtain ⟨n, hn⟩ := exists_nat_gt (K / log 3)
  obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf n
  have := bound S hS
  rw [hcard] at this
  have hl3 : 0 < log 3 := log_pos (by norm_num)
  rw [div_lt_iff₀ hl3] at hn
  linarith

/-- **Wording (1) closed.** A Definition whose power-map clause held at every `L` with one constant
would prove that there are only finitely many base-2 Wieferich primes. -/
theorem uniform_price_imp_wieferich_finite {ε C : ℝ} (h : ∀ L, PerLClause ε C L) :
    Wieferich2.Finite :=
  allPrimes_imp_wieferich_finite (perL_uniform_imp_allPrimes h)

end DefinitionWordings.UniformPowerMap
