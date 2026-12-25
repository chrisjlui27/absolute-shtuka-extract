import Mathlib

/-!
# The power-map clause for the carries

Machine checks for `research/power-map-clause/power-map-clause-memo.md` (project files, Dec 25).
Mathlib only.

The carries clause of the Definition says that at a prime `p` the carries are classes of Frobenius
lifts. The power-map clause adds: they are compatible with the power maps `[L] : t ↦ t ^ L`.

* `logLift_comp_pow_iff`, `logLift_fixed_unique`. The Frobenius lifts modulo `p ^ 2` of the line
  with the two marked points `0, ∞` are `φ_u(t) = u t ^ p` with `u ≡ 1` modulo `p`, a torsor under
  `u = 1 + p c`. The power map `[L]` commutes with `φ_u` iff `u ^ L = u`; for `u = 1 + p c` this is
  `p ∣ (L - 1) c`. So one power map with `L ≢ 1 (mod p)` leaves only the toric lift `t ↦ t ^ p`.
* `fermatQuotient_pow`. The zero set of the carry of `φ_{1+pc}` on integers is the level set
  `q_p(x) ≡ -c` of the Fermat quotient, and `q_p(x ^ L) ≡ L q_p(x)`: power maps move level `c` to
  level `L c`. Only the level `0` (the Wieferich set) is stable.
* `chain_rule_mod_sq`. The first carry obeys the chain rule of `t ↦ t ^ L`:
  `(x ^ L) ^ p - x ^ L ≡ L x ^ (L - 1) (x ^ p - x)` modulo `p ^ 2`.
* `wieferichDepth_pow`. At all depths (odd `p`): the order of vanishing of the carry of `a / c` at
  `p` shifts under `[L]` by exactly `v_p(L)`, the different of the Kummer map:
  `v_p(c ^ ((p-1) L) - a ^ ((p-1) L)) = v_p(c ^ (p-1) - a ^ (p-1)) + v_p(L)` (lifting the exponent).
-/

namespace PowerMapClause

open Polynomial

section Torsor

variable {R : Type*} [CommRing R]

/-- `[L] ∘ φ_u = φ_u ∘ [L]` for the lift `φ_u(t) = u t ^ p` and the power map `t ↦ t ^ L`, as
substitutions of polynomials, iff `u ^ L = u`. -/
theorem logLift_comp_pow_iff (u : R) (p L : ℕ) :
    (C u * X ^ p).comp (X ^ L) = (X ^ L : R[X]).comp (C u * X ^ p) ↔ u ^ L = u := by
  simp only [mul_comp, C_comp, pow_comp, X_comp]
  rw [mul_pow, ← C_pow, ← pow_mul, ← pow_mul, mul_comm L p]
  constructor
  · intro h
    have := congrArg (fun f : R[X] => f.coeff (p * L)) h
    simp only [coeff_C_mul_X_pow, ite_true] at this
    exact this.symm
  · intro h; rw [h]

/-- `(1 + p c) ^ L ≡ 1 + p c L` modulo `p ^ 2`. -/
theorem one_add_pow_modEq (p c : ℤ) (L : ℕ) :
    (p ^ 2 : ℤ) ∣ (1 + p * c) ^ L - (1 + p * c * L) := by
  have h := sq_dvd_add_pow_sub_sub (p * c) (1 : ℤ) L
  have h2 : (p ^ 2 : ℤ) ∣ (p * c) ^ 2 := by rw [mul_pow]; exact dvd_mul_right _ _
  have := h2.trans h
  simpa [one_pow, add_comm, sub_sub, add_comm (1 : ℤ)] using this

/-- **The torsor of log lifts.** In `ℤ / p ^ 2`, `[L]` commutes with `φ_{1+pc}` iff
`p ∣ (L - 1) c`. -/
theorem logLift_commute_iff (p : ℕ) [hp : Fact p.Prime] (c : ℤ) (L : ℕ) :
    (1 + p * c : ℤ) ^ L ≡ 1 + p * c [ZMOD (p : ℤ) ^ 2] ↔ (p : ℤ) ∣ ((L : ℤ) - 1) * c := by
  have key := one_add_pow_modEq (p : ℤ) c L
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [Int.modEq_iff_dvd]
  have e : (1 + p * c : ℤ) - (1 + p * c) ^ L =
      -((p : ℤ) * (((L : ℤ) - 1) * c)) - ((1 + p * c) ^ L - (1 + p * c * L)) := by ring
  rw [e, dvd_sub_left key, dvd_neg, pow_two, mul_dvd_mul_iff_left hp0]

end Torsor

section Uniq

/-- **Uniqueness.** If one power map `[L]` with `p ∤ L - 1` commutes with `φ_{1+pc}` modulo
`p ^ 2`, then `p ∣ c`: the lift is the toric lift `t ↦ t ^ p`. -/
theorem logLift_fixed_unique (p : ℕ) [hp : Fact p.Prime] (c : ℤ) (L : ℕ)
    (hL : ¬ (p : ℤ) ∣ (L : ℤ) - 1)
    (h : (1 + p * c : ℤ) ^ L ≡ 1 + p * c [ZMOD (p : ℤ) ^ 2]) : (p : ℤ) ∣ c := by
  have := (logLift_commute_iff p c L).1 h
  exact ((Nat.prime_iff_prime_int.mp hp.out).dvd_or_dvd this).resolve_left hL

end Uniq

/-- **Fermat quotients scale under power maps.** If `x ^ (p - 1) ≡ 1 + p q` modulo `p ^ 2` then
`(x ^ L) ^ (p - 1) ≡ 1 + p (L q)`. -/
theorem fermatQuotient_pow (p x q : ℤ) (L : ℕ)
    (h : (p ^ 2 : ℤ) ∣ x ^ (p.toNat - 1) - (1 + p * q)) :
    (p ^ 2 : ℤ) ∣ (x ^ L) ^ (p.toNat - 1) - (1 + p * (L * q)) := by
  obtain ⟨k, hk⟩ := h
  have hx : x ^ (p.toNat - 1) = 1 + p * (q + p * k) := by linear_combination hk
  have e : (x ^ L) ^ (p.toNat - 1) = (1 + p * (q + p * k)) ^ L := by
    rw [← pow_mul, mul_comm, pow_mul, hx]
  rw [e]
  have key := one_add_pow_modEq p (q + p * k) L
  have : (1 + p * (q + p * k)) ^ L - (1 + p * (L * q)) =
      ((1 + p * (q + p * k)) ^ L - (1 + p * (q + p * k) * L)) + p ^ 2 * (k * L) := by ring
  rw [this]; exact dvd_add key (dvd_mul_right _ _)

/-- **Chain rule for the first carry.** `(x ^ L) ^ p - x ^ L ≡ L x ^ (L - 1) (x ^ p - x)` modulo
`p ^ 2`: the carry `δ(t) = (t - t ^ p) / p` satisfies `δ(t ^ L) ≡ L t ^ (L - 1) δ(t)` mod `p`. -/
theorem chain_rule_mod_sq (p : ℕ) [hp : Fact p.Prime] (x : ℤ) (L : ℕ) :
    (p ^ 2 : ℤ) ∣ (x ^ L) ^ p - x ^ L - L * x ^ (L - 1) * (x ^ p - x) := by
  have hdvd : (p : ℤ) ∣ x ^ p - x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rw [ZMod.pow_card, sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have e : (x ^ L) ^ p = (x + p * k) ^ L := by
    rw [← pow_mul, mul_comm, pow_mul, ← hk]; ring
  rw [e, hk]
  have h := sq_dvd_add_pow_sub_sub ((p : ℤ) * k) x L
  have h2 : ((p : ℤ) ^ 2) ∣ ((p : ℤ) * k) ^ 2 := by rw [mul_pow]; exact dvd_mul_right _ _
  have := h2.trans h
  convert this using 1; ring

/-- **Wieferich depth under power maps** (odd `p`, lifting the exponent). For integers `a, c`
prime to `p`, `v_p(c ^ ((p-1) L) - a ^ ((p-1) L)) = v_p(c ^ (p-1) - a ^ (p-1)) + v_p(L)`. The
Wieferich depth of `a / c` at `p` is the left order minus one, so `[L]` adds `v_p(L)`: nothing
for a tame power map, the different `v_p(L)` for a wild one. -/
theorem wieferichDepth_pow (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p) {a c : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (hc : ¬ (p : ℤ) ∣ c) (L : ℕ) :
    emultiplicity (p : ℤ) ((c ^ (p - 1)) ^ L - (a ^ (p - 1)) ^ L) =
      emultiplicity (p : ℤ) (c ^ (p - 1) - a ^ (p - 1)) + emultiplicity p L := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have cop : ∀ {y : ℤ}, ¬ (p : ℤ) ∣ y → IsCoprime y p := fun hy =>
    ((Irreducible.coprime_iff_not_dvd hpZ.irreducible).2 hy).symm
  have fa := Int.ModEq.pow_card_sub_one_eq_one hp.out (cop ha)
  have fc := Int.ModEq.pow_card_sub_one_eq_one hp.out (cop hc)
  have hxy : (p : ℤ) ∣ c ^ (p - 1) - a ^ (p - 1) := (fa.trans fc.symm).dvd
  have hx : ¬ (p : ℤ) ∣ c ^ (p - 1) := by
    intro h
    exact hc (hpZ.dvd_of_dvd_pow h)
  exact Int.emultiplicity_pow_sub_pow hp.out hodd hxy hx L

end PowerMapClause
