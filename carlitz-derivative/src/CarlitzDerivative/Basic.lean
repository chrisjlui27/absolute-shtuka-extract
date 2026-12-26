/-
Carlitz-type model for "where does Mason–Stothers' derivative go" (Dec 25 2026).

Equal characteristic keeps the Frobenius half of the Definition's derivative clause and kills the carry.
This file records the structural facts that the memo
`research/carlitz-derivative/carlitz-derivative-memo.md` uses:

* `ghost_add_coordinatewise`: the `A`-typical ghost map `x₀^Q + P·x₁` of `F_q[T]`-Witt vectors is
  additive for coordinatewise addition in characteristic `p`, so the additive law has no carry.
  `witt_carry_ne_zero` is the contrast over `ℤ` (the carry of `1 + 1`).
* The Carlitz Fermat quotient `δ f = (f^p − f)/(X^p − X)` on `𝔽_p[X]`: it is defined
  (`carlitz_dvd`), additive with no carry (`carlitz_add`), satisfies the Frobenius-twisted Leibniz
  rule (`carlitz_leibniz`), and its kernel is the constants (`frob_fixed_iff_const`), so Frobenius
  pullbacks do not escape it.
* The Moore form `M a b = a^p b − a b^p` (its Wronskian): three legs hold exactly
  (`moore_three_legs`); `M = 0` on a coprime pair forces units (`moore_kernel`); the pullback triple
  is seen (`moore_pullback_ne_zero`) where the ordinary Wronskian vanishes
  (`wronskian_pullback_eq_zero`); but there is no order drop (`moore_order_exact`), so its pole law
  gives no inequality.
* `derivation_eq_derivative_smul`: every derivation of `K[X]`, into any module (a completion at one
  place included), is `D X • d/dX`. So in a function field the infinitesimal lift at one place is the
  global derivation, and "a local derivation with no global one" does not exist there.
-/
import Mathlib

open Polynomial

namespace CarlitzDerivative

/-! ### 1. No additive carry in equal characteristic -/

/-- Ghost component `w₁ = x₀^(p^n) + P·x₁` of `F_q[T]`-typical Witt vectors (`Q = p^n`, `P` the
place) is additive for coordinatewise addition: the additive law has no carry. -/
theorem ghost_add_coordinatewise {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (n : ℕ) (P x₀ x₁ y₀ y₁ : R) :
    (x₀ + y₀) ^ (p ^ n) + P * (x₁ + y₁) = (x₀ ^ (p ^ n) + P * x₁) + (y₀ ^ (p ^ n) + P * y₁) := by
  rw [add_pow_char_pow]; ring

/-- Contrast over `ℤ`: the Witt carry of `1 + 1` is `(2^p − 2)/p ≠ 0`, because `2^p ≠ 2`. -/
theorem witt_carry_ne_zero (p : ℕ) (hp : p.Prime) : ((1 : ℤ) + 1) ^ p ≠ 1 ^ p + 1 ^ p := by
  have h2 : (2 : ℤ) ≤ 2 ^ (p - 1) := by
    have : 1 ≤ p - 1 := by have := hp.two_le; omega
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (p - 1) := pow_le_pow_right₀ (by norm_num) this
  have hp1 : p = (p - 1) + 1 := by have := hp.two_le; omega
  intro h
  norm_num at h
  rw [hp1, pow_succ] at h
  nlinarith

/-! ### 2. The Carlitz Fermat quotient on `𝔽_p[X]` -/

variable (p : ℕ) [hp : Fact p.Prime]

/-- `X^p − X` divides `f^p − f`: the Carlitz Fermat quotient at the degree-one places is defined. -/
theorem carlitz_dvd (f : (ZMod p)[X]) : (X ^ p - X : (ZMod p)[X]) ∣ f ^ p - f := by
  have h := sub_dvd_eval_sub (X ^ p : (ZMod p)[X]) X (f.map C)
  rw [eval_map, eval_map, ← comp, ← comp, comp_X, ← expand_eq_comp_X_pow, ZMod.expand_card] at h
  exact h

/-- The Carlitz quotient is additive: no carry. -/
theorem carlitz_add (f g : (ZMod p)[X]) :
    (f + g) ^ p - (f + g) = (f ^ p - f) + (g ^ p - g) := by
  rw [add_pow_char]; ring

/-- Frobenius-twisted Leibniz rule (numerators): `δ(fg) = f^p δg + g δf`. -/
theorem carlitz_leibniz (f g : (ZMod p)[X]) :
    (f * g) ^ p - f * g = f ^ p * (g ^ p - g) + g * (f ^ p - f) := by
  ring

/-- The kernel of the Carlitz quotient is the constants: `f^p = f` forces `deg f = 0`. -/
theorem frob_fixed_iff_const (f : (ZMod p)[X]) (h : f ^ p = f) : f = C (f.coeff 0) := by
  apply eq_C_of_natDegree_eq_zero
  have hd := congrArg natDegree h
  rw [natDegree_pow] at hd
  have : 2 ≤ p := hp.out.two_le
  nlinarith [Nat.zero_le f.natDegree]

/-! ### 3. The Moore form (Wronskian of the Carlitz quotient) -/

/-- Moore form `a^p b − a b^p`; divided by `X^p − X` it is `a^p δb − b^p δa`. -/
def moore {R : Type*} [CommRing R] (n : ℕ) (a b : R) : R := a ^ n * b - a * b ^ n

/-- Three legs, exactly: `a + b + c = 0` gives the same Moore form for every pair of legs. -/
theorem moore_three_legs {R : Type*} [CommRing R] [CharP R p] (a b c : R) (h : a + b + c = 0) :
    moore p a b = moore p b c ∧ moore p b c = moore p c a := by
  have hc : c = -(a + b) := by linear_combination h
  have hneg : c ^ p = -(a ^ p + b ^ p) := by
    rw [hc, neg_eq_neg_one_mul, mul_pow, neg_one_pow_char R p, add_pow_char]; ring
  unfold moore
  constructor <;> rw [hneg] <;> rw [hc] <;> ring

/-- `M a b = 0` on a coprime pair of non-zero polynomials forces `a` to be a unit (and by symmetry
`b`): the kernel of the Carlitz route is the constants, not `K[X^p]`. -/
theorem moore_kernel {K : Type*} [Field K] (n : ℕ) (hn : 2 ≤ n) (a b : K[X]) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : IsCoprime a b) (h : moore n a b = 0) : IsUnit a := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  unfold moore at h
  have h' : a * b * (a ^ (m + 1) - b ^ (m + 1)) = 0 := by linear_combination h
  have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
  have heq : a ^ (m + 1) = b ^ (m + 1) := by
    have := (mul_eq_zero.mp h').resolve_left hab0
    exact sub_eq_zero.mp this
  have hdvd : a ∣ b ^ (m + 1) := by rw [← heq]; exact dvd_pow_self a (by omega)
  exact (hab.pow_right (n := m + 1)).isUnit_of_dvd' dvd_rfl hdvd

/-- The Frobenius pullback `X^p + 1 = (X + 1)^p` is seen by the Moore form ... -/
theorem moore_pullback_ne_zero : moore p (X ^ p : (ZMod p)[X]) 1 ≠ 0 := by
  unfold moore
  have h2 : 2 ≤ p := hp.out.two_le
  intro h
  have := congrArg natDegree (sub_eq_zero.mp h)
  rw [one_pow, mul_one, mul_one, ← pow_mul, natDegree_X_pow, natDegree_X_pow] at this
  nlinarith

/-- ... while the ordinary Wronskian `a b' − a' b` of the pullback is `0`. -/
theorem wronskian_pullback_eq_zero :
    (X ^ p : (ZMod p)[X]) * derivative 1 - derivative (X ^ p) * 1 = 0 := by
  simp [derivative_X_pow]

/-- No order drop: if `a = X^e u` with `u(0) ≠ 0`, `b(0) ≠ 0`, `e ≥ 1`, then the Moore form vanishes
to order exactly `e` at `0` (the Wronskian vanishes to order `e − 1`). -/
theorem moore_order_exact {K : Type*} [Field K] (n : ℕ) (hn : 2 ≤ n) (e : ℕ) (he : 1 ≤ e)
    (u b : K[X]) (hu : u.eval 0 ≠ 0) (hb : b.eval 0 ≠ 0) :
    X ^ e ∣ moore n (X ^ e * u) b ∧ ¬ X ^ (e + 1) ∣ moore n (X ^ e * u) b := by
  have key : moore n (X ^ e * u) b = X ^ e * (X ^ (e * (n - 1)) * u ^ n * b - u * b ^ n) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold moore
    simp only [Nat.add_sub_cancel, mul_pow, ← pow_mul]
    rw [show e * (m + 1) = e + e * m by ring, pow_add]
    ring
  refine ⟨⟨_, key⟩, ?_⟩
  rw [key, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero), X_dvd_iff,
    coeff_zero_eq_eval_zero]
  have hpos : 0 < e * (n - 1) := Nat.mul_pos (by omega) (by omega)
  simp only [eval_sub, eval_mul, eval_pow, eval_X, zero_pow hpos.ne', zero_mul, zero_sub,
    neg_eq_zero]
  exact mul_ne_zero hu (pow_ne_zero _ hb)

/-! ### 4. In a function field, a local derivation is the global one -/

/-- Every `K`-derivation of `K[X]` into any `K[X]`-module (for instance the completion at one place)
is `D X • d/dX`. So the infinitesimal lift at one place determines the global derivation. -/
theorem derivation_eq_derivative_smul {K A : Type*} [CommRing K] [AddCommMonoid A] [Module K A]
    [Module K[X] A] [IsScalarTower K K[X] A] (D : Derivation K K[X] A) (f : K[X]) :
    D f = derivative f • D X := by
  have : D = mkDerivation K (D X) := derivation_ext (by simp)
  rw [this, mkDerivation_apply, mkDerivation_X]

end CarlitzDerivative
