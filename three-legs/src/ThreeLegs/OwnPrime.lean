import Mathlib

/-!
# Own-prime addition tensor over ℤ_ℓ: the Y-basis, the slope bound, the Jordan bridge identity

Companion to `research/own-prime-atg/` (thread "Build out ATG theory at the own prime").

* `wrap_map_eq_zero`: in the Y-basis of ℤ[ℤ/q] = ℤ[Y]/((1+Y)^q − 1), q = p^k, every structure
  constant coming from a product Y^i·Y^j with i + j ≥ q is divisible by p. So the unit entries
  of the integral addition tensor in this basis are exactly the truncated triangle i + j < q,
  and the residue end (ε = 0) of the valued functional is the KSS triangle.
* `tri_eq`: on the triangle nothing is reduced: Y^n mod f = Y^n for n < q.
* `slope_ge_half`: the averaging step behind the generic-end slope bound c ≥ 1/2.
* `bridge_identity`: (ℓ − x)^(m q) = (ℓ^q − x^q)^m in characteristic p (Jordan bridge, memo §1).
-/

open Polynomial

namespace ThreeLegs.OwnPrime

/-- The cyclic relation in the variable `Y = g - 1`: `(1 + Y)^q - 1`. -/
noncomputable def cycRel (q : ℕ) : ℤ[X] := (1 + X) ^ q - 1

lemma one_add_X_pow_degree (q : ℕ) : (((1 : ℤ[X]) + X) ^ q).degree = (q : WithBot ℕ) := by
  have : ((1 : ℤ[X]) + X) = X + C 1 := by simp [add_comm]
  rw [this, degree_pow, degree_X_add_C]; simp

lemma cycRel_monic {q : ℕ} (hq : 0 < q) : (cycRel q).Monic := by
  unfold cycRel
  have h1 : (((1 : ℤ[X]) + X) ^ q).Monic := by
    have : ((1 : ℤ[X]) + X) = X + C 1 := by simp [add_comm]
    rw [this]; exact (monic_X_add_C 1).pow q
  refine h1.sub_of_left ?_
  rw [one_add_X_pow_degree, degree_one]
  exact_mod_cast hq

lemma cycRel_degree {q : ℕ} (hq : 0 < q) : (cycRel q).degree = q := by
  unfold cycRel
  rw [degree_sub_eq_left_of_degree_lt, one_add_X_pow_degree]
  rw [one_add_X_pow_degree, degree_one]; exact_mod_cast hq

/-- Mod p the cyclic relation is `Y^q` (Frobenius: (1+Y)^(p^k) = 1 + Y^(p^k)). -/
lemma cycRel_map (p k : ℕ) [hp : Fact p.Prime] :
    (cycRel (p ^ k)).map (Int.castRingHom (ZMod p)) = X ^ (p ^ k) := by
  unfold cycRel
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
    map_X]
  rw [add_pow_char_pow]; simp

/-- Off the triangle (i + j = n ≥ q) every Y-basis structure constant is divisible by p. -/
theorem wrap_map_eq_zero (p k n : ℕ) [hp : Fact p.Prime] (hn : p ^ k ≤ n) :
    ((X ^ n : ℤ[X]) %ₘ cycRel (p ^ k)).map (Int.castRingHom (ZMod p)) = 0 := by
  have hq : 0 < p ^ k := pow_pos hp.out.pos k
  rw [map_modByMonic _ (cycRel_monic hq), cycRel_map, Polynomial.map_pow, map_X]
  exact (modByMonic_eq_zero_iff_dvd (monic_X_pow _)).2 (pow_dvd_pow X hn)

/-- On the triangle (n < q) the product Y^i·Y^j = Y^n is already reduced: unit entry 1. -/
theorem tri_eq {q n : ℕ} (hn : n < q) : (X ^ n : ℤ[X]) %ₘ cycRel q = X ^ n := by
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le n) hn
  rw [(modByMonic_eq_self_iff (cycRel_monic hq)).2]
  rw [degree_X_pow, cycRel_degree hq]; exact_mod_cast hn

/-- Averaging step of the slope bound. If every support point s has valuation `v s ≥ d s / L`
(d = a + b − c, L = q − 1) and a law with uniform marginals has `E d = L/2`
(E a = E b = E c = (q−1)/2), then `E v ≥ 1/2`. -/
theorem slope_ge_half {ι : Type*} (s : Finset ι) (w v d : ι → ℝ) (L : ℝ) (hL : 0 < L)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hv : ∀ i ∈ s, d i / L ≤ v i)
    (hmean : ∑ i ∈ s, w i * d i = L / 2) : 1 / 2 ≤ ∑ i ∈ s, w i * v i := by
  have h : ∑ i ∈ s, w i * (d i / L) ≤ ∑ i ∈ s, w i * v i :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hv i hi) (hw i hi)
  have h2 : ∑ i ∈ s, w i * (d i / L) = (∑ i ∈ s, w i * d i) / L := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [h2, hmean] at h
  have : L / 2 / L = 1 / 2 := by field_simp
  linarith

/-- Jordan bridge identity: in characteristic p, with ℓ = x + y, the relation y^(mq) = 0
becomes (ℓ^q − x^q)^m = 0, so A_{mq} ⊗ A_{mq} is q copies of the q-fold inflation of
A_m ⊗ A_m as a k[ℓ]-module. -/
theorem bridge_identity {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p]
    (l x : R) (m k : ℕ) : (l - x) ^ (m * p ^ k) = (l ^ p ^ k - x ^ p ^ k) ^ m := by
  rw [mul_comm, pow_mul, sub_pow_char_pow]

end ThreeLegs.OwnPrime
