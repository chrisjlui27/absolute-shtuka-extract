import Mathlib

/-!
# The addition tensor at its own prime and away from it

The relation `a + b = c` on a finite cyclic group `ℤ/N` is the structure tensor of the group algebra
`k[ℤ/N] = k[X]/(X^N - 1)`: the three legs are `a`, `b` and `a + b`. This file proves the algebra
behind the two cases of the three-leg clause.

* **Away from the prime** (`ℓ ∤ N`): `X^N - 1` is separable over every field of characteristic
  `ℓ` (`separable_X_pow_sub_one`), so over the algebraic closure the algebra is a product of copies
  of the field and the tensor is the unit tensor `⟨N⟩`: flat.
* **At the prime** (`N = p^n`, characteristic `p`): Frobenius is additive, so
  `X^(p^n) - 1 = (X - 1)^(p^n)` (`X_pow_sub_one_eq`), the polynomial is not separable
  (`not_separable_X_pow_sub_one`), and the group algebra is the truncated polynomial algebra
  `k[Y]/(Y^(p^n))` (`cyclicEquivTruncated`, `Y = X - 1`): one nilpotent block of full length
  `p^n` (`truncated_pow_ne_zero`, `truncated_pow_eq_zero`).
* **Carries decide the block length.** In any commutative ring of characteristic `p`, an element of
  order dividing `p^k` is `1` plus a nilpotent of index at most `p^k` (`sub_one_pow_eq_zero`). So in
  the elementary group `(ℤ/p)^n` (no carries) every block has length at most `p`, while the cyclic
  group `ℤ/p^n` (with carries) has one block of length `p^n`.
* **The carry itself.** Over `ℤ`, `(x + y)^p - x^p - y^p` is divisible by `p`
  (`prime_dvd_add_pow_sub`); the quotient is the Witt carry `C_p(x, y)`, the obstruction to
  additivity of Frobenius modulo `p²`. For `1 + 1 = 2` it is `(2^p - 2)/p`, and it vanishes modulo
  `p` exactly when `p² ∣ 2^p - 2` (`carry_one_one_dvd_iff`): the Wieferich condition.
-/

open Polynomial

namespace ThreeLegs

section Frobenius

variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- Frobenius additivity at the own prime: `X^(p^n) - 1 = (X - 1)^(p^n)`. -/
theorem X_pow_sub_one_eq (n : ℕ) : (X : R[X]) ^ (p ^ n) - 1 = (X - 1) ^ (p ^ n) := by
  rw [sub_pow_char_pow, one_pow]

/-- In characteristic `p`, an element `g` with `g^(p^k) = 1` is `1` plus a nilpotent whose index is
at most `p^k`. Applied to a group algebra: the unipotent block of `g` is no longer than the order
of `g`, so in `(ℤ/p)^n` every block has length at most `p`. -/
theorem sub_one_pow_eq_zero {g : R} {k : ℕ} (hg : g ^ (p ^ k) = 1) : (g - 1) ^ (p ^ k) = 0 := by
  rw [sub_pow_char_pow, one_pow, hg, sub_self]

/-- The Taylor shift `X ↦ X + 1` carries the ideal of `X^(p^n) - 1` to the ideal of `X^(p^n)`. -/
theorem span_map_taylor (n : ℕ) :
    Ideal.span {(X : R[X]) ^ (p ^ n)} =
      (Ideal.span {(X : R[X]) ^ (p ^ n) - 1}).map ((taylorEquiv (1 : R) : R[X] ≃ₐ[R] R[X]) :
        R[X] →+* R[X]) := by
  rw [Ideal.map_span, Set.image_singleton, X_pow_sub_one_eq p n]
  congr 2
  symm
  change taylorAlgHom (1 : R) ((X - 1) ^ (p ^ n)) = X ^ (p ^ n)
  rw [map_pow, map_sub, map_one, taylorAlgHom_apply, taylor_X, map_one, add_sub_cancel_right]

/-- **The cyclic group algebra at its own prime is a single truncated polynomial algebra.**
`R[X]/(X^(p^n) - 1) ≃ R[Y]/(Y^(p^n))`, with `Y = X - 1`. -/
noncomputable def cyclicEquivTruncated (n : ℕ) :
    (R[X] ⧸ Ideal.span {(X : R[X]) ^ (p ^ n) - 1}) ≃ₐ[R] (R[X] ⧸ Ideal.span {(X : R[X]) ^ (p ^ n)}) :=
  Ideal.quotientEquivAlg _ _ (taylorEquiv (1 : R)) (span_map_taylor p n)

theorem cyclicEquivTruncated_mk_X_sub_one (n : ℕ) :
    cyclicEquivTruncated p n (Ideal.Quotient.mk _ (X - 1)) =
      Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ (p ^ n)}) X := by
  change Ideal.Quotient.mk _ (taylor (1 : R) (X - 1)) = _
  rw [map_sub, taylor_X, taylor_one, add_sub_cancel_right]

end Frobenius

section Block

variable {R : Type*} [CommRing R] [Nontrivial R]

omit [Nontrivial R] in
/-- In `R[Y]/(Y^N)` the class of `Y` has nilpotency index exactly `N`: `Y^N = 0` ... -/
theorem truncated_pow_eq_zero (N : ℕ) :
    (Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ N}) X) ^ N = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

/-- ... and `Y^(N-1) ≠ 0`: one Jordan block of full length. -/
theorem truncated_pow_ne_zero {N : ℕ} (hN : 0 < N) :
    (Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ N}) X) ^ (N - 1) ≠ 0 := by
  rw [← map_pow, Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  intro h
  have := (X_pow_dvd_iff.1 h) (N - 1) (by omega)
  simp at this

/-- **One block of length `p^n` at the own prime.** In the cyclic group algebra
`R[X]/(X^(p^n) - 1)` of characteristic `p`, the element `X - 1` (generator minus one) is nilpotent
of index exactly `p^n`, the order of the group. -/
theorem cyclic_block_length (p : ℕ) [Fact p.Prime] [CharP R p] (n : ℕ) :
    (Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ (p ^ n) - 1}) (X - 1)) ^ (p ^ n) = 0 ∧
    (Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ (p ^ n) - 1}) (X - 1)) ^ (p ^ n - 1) ≠ 0 := by
  constructor
  · apply (cyclicEquivTruncated (R := R) p n).injective
    rw [map_pow, cyclicEquivTruncated_mk_X_sub_one, map_zero]
    exact truncated_pow_eq_zero _
  · intro h
    apply truncated_pow_ne_zero (R := R) (Nat.pos_of_ne_zero (pow_ne_zero n (Fact.out : p.Prime).ne_zero))
    have := congrArg (cyclicEquivTruncated (R := R) p n) h
    rwa [map_pow, cyclicEquivTruncated_mk_X_sub_one, map_zero] at this

end Block

section Separable

variable {F : Type*} [Field F]

/-- **Flat away from the prime.** If `N` is invertible in `F`, `X^N - 1` is separable: over the
algebraic closure `F[ℤ/N]` splits into `N` copies of the field, so the addition tensor is the unit
tensor `⟨N⟩`. -/
theorem separable_X_pow_sub_one {N : ℕ} (hN : (N : F) ≠ 0) : ((X : F[X]) ^ N - 1).Separable := by
  simpa using separable_X_pow_sub_C (1 : F) hN one_ne_zero

/-- **Not flat at the prime.** In characteristic `p`, `X^(p^n) - 1` is not separable for `n ≥ 1`. -/
theorem not_separable_X_pow_sub_one (p : ℕ) [Fact p.Prime] [CharP F p] {n : ℕ} (hn : 0 < n) :
    ¬ ((X : F[X]) ^ (p ^ n) - 1).Separable := by
  intro h
  have sq := h.squarefree
  rw [X_pow_sub_one_eq p n] at sq
  have hp : 2 ≤ p ^ n := by
    calc 2 ≤ p := (Fact.out : p.Prime).two_le
      _ ≤ p ^ n := Nat.le_self_pow hn.ne' p
  have hdvd : (X - 1 : F[X]) * (X - 1) ∣ (X - 1) ^ (p ^ n) := by
    rw [← pow_two]; exact pow_dvd_pow _ hp
  exact (X_sub_C_ne_zero (1 : F) |> fun h0 => not_isUnit_X_sub_C (1 : F)) (by
    simpa using sq _ hdvd)

end Separable

section Carry

/-- Frobenius is additive modulo `p`: `p ∣ (x + y)^p - x^p - y^p`. -/
theorem prime_dvd_add_pow_sub (p : ℕ) [hp : Fact p.Prime] (x y : ℤ) :
    (p : ℤ) ∣ (x + y) ^ p - x ^ p - y ^ p := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [add_pow_char, sub_sub, sub_self]

/-- The Witt carry `C_p(x, y) = ((x + y)^p - x^p - y^p) / p`, the obstruction to additivity of
Frobenius modulo `p²`. (The sign convention is the opposite of `S₁` in Witt addition.) -/
def carry (p : ℕ) (x y : ℤ) : ℤ := ((x + y) ^ p - x ^ p - y ^ p) / p

theorem carry_mul (p : ℕ) [Fact p.Prime] (x y : ℤ) :
    carry p x y * p = (x + y) ^ p - x ^ p - y ^ p :=
  Int.ediv_mul_cancel (prime_dvd_add_pow_sub p x y)

/-- **The carry of `1 + 1 = 2` vanishes modulo `p` iff `p² ∣ 2^p - 2`** (the Wieferich condition at
base 2 for odd `p`). -/
theorem carry_one_one_dvd_iff (p : ℕ) [Fact p.Prime] :
    (p : ℤ) ∣ carry p 1 1 ↔ (p : ℤ) ^ 2 ∣ 2 ^ p - 2 := by
  have h := carry_mul p 1 1
  norm_num at h
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [show (2 : ℤ) ^ p - 2 = carry p 1 1 * p by rw [h]; ring, pow_two]
  exact (mul_dvd_mul_iff_right hp0).symm

end Carry

end ThreeLegs
