import Mathlib

/-!
# Orbit dictionary on 𝔸/ℚ^× at the Bost–Connes finite level ℤ/N

Slug `orbit-frobenius`. Finite-level theorems for the Connes orbit dictionary:
* iterated prime orbits (von Mangoldt) sum to the height `log N`;
* primitive orbits sum to `log rad N`;
* the reduced quotient `(ℤ/N)_red` is `ℤ/rad N` (residue divisor = radical);
* Frobenius on `μ_N` in characteristic `p` is multiplication by `p` on `ℤ/N`;
* the abc-shaped corollary: primitive trace ≤ iterate trace (the easy direction).
-/

open Finset ArithmeticFunction

namespace OrbitFrobenius

/-- The radical, as the product of the prime factors. -/
def rad (N : ℕ) : ℕ := ∏ p ∈ N.primeFactors, p

lemma rad_pos (N : ℕ) : 0 < rad N :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma rad_dvd (N : ℕ) : rad N ∣ N := Nat.prod_primeFactors_dvd N

/-! ## 1(a) Iterated orbits = height -/

/-- **Iterate trace = height.** `Σ_{d ∣ N} Λ(d) = log N`: each prime orbit of length `log p`
counted with its iterates `p^k ∣ N`. -/
theorem iterate_trace (N : ℕ) : ∑ d ∈ N.divisors, Λ d = Real.log N :=
  vonMangoldt_sum

/-! ## 1(b) Primitive orbits = radical -/

/-- **Primitive trace = log rad.** -/
theorem primitive_trace (N : ℕ) :
    ∑ p ∈ N.primeFactors, Real.log p = Real.log (rad N) := by
  unfold rad
  rw [Nat.cast_prod, Real.log_prod]
  intro p hp
  exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

/-- Primitive orbits are exactly the `d ∣ N` with `Λ d = log d` prime: the primitive trace is
the von Mangoldt sum restricted to primes. -/
theorem primitive_trace_eq_vonMangoldt (N : ℕ) :
    ∑ p ∈ N.primeFactors, Λ p = Real.log (rad N) := by
  rw [← primitive_trace]
  exact Finset.sum_congr rfl fun p hp => vonMangoldt_apply_prime (Nat.prime_of_mem_primeFactors hp)

/-- **Primitive trace ≤ iterate trace**, i.e. `log rad N ≤ log N`, orbit-theoretically. -/
theorem primitive_le_iterate (N : ℕ) (hN : N ≠ 0) :
    Real.log (rad N) ≤ ∑ d ∈ N.divisors, Λ d := by
  rw [← primitive_trace_eq_vonMangoldt]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => vonMangoldt_nonneg
  intro p hp
  exact Nat.mem_divisors.2 ⟨Nat.dvd_of_mem_primeFactors hp, hN⟩

/-! ## 1(c) Residue divisor size = rad: `(ℤ/N)_red ≃ ℤ/rad N` -/

/-- `x ∈ ℤ/N` is nilpotent iff `rad N ∣ x.val`. -/
theorem isNilpotent_iff (N : ℕ) [NeZero N] (x : ZMod N) :
    IsNilpotent x ↔ rad N ∣ x.val := by
  constructor
  · rintro ⟨k, hk⟩
    have hk' : N ∣ x.val ^ k := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_pow, ZMod.natCast_zmod_val]; exact hk
    apply Finset.prod_primes_dvd
    · intro p hp; exact (Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp))
    · intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).dvd_of_dvd_pow
        ((Nat.dvd_of_mem_primeFactors hp).trans hk')
  · intro h
    refine ⟨N, ?_⟩
    have h1 : N ∣ rad N ^ N := Nat.dvd_prod_primeFactors_pow_self (NeZero.ne N)
    have h2 : N ∣ x.val ^ N := h1.trans (pow_dvd_pow_of_dvd h N)
    rw [← ZMod.natCast_zmod_val x, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact h2

/-- The kernel of reduction `ℤ/N → ℤ/rad N` is the nilradical of `ℤ/N`. -/
theorem ker_castHom_eq_nilradical (N : ℕ) [NeZero N] :
    RingHom.ker (ZMod.castHom (rad_dvd N) (ZMod (rad N))) = nilradical (ZMod N) := by
  ext x
  rw [RingHom.mem_ker, mem_nilradical, isNilpotent_iff, ZMod.castHom_apply,
    ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]

/-- **Residue divisor = radical.** `(ℤ/N) ⧸ nilradical ≃+* ℤ/rad N`. -/
noncomputable def reducedEquiv (N : ℕ) [NeZero N] :
    ZMod N ⧸ nilradical (ZMod N) ≃+* ZMod (rad N) :=
  (Ideal.quotEquivOfEq (ker_castHom_eq_nilradical N).symm).trans
    (RingHom.quotientKerEquivOfSurjective (ZMod.castHom_surjective (rad_dvd N)))

/-- Cardinality form: `|(ℤ/N)_red| = rad N`. -/
theorem card_reduced (N : ℕ) [NeZero N] :
    Nat.card (ZMod N ⧸ nilradical (ZMod N)) = rad N := by
  rw [Nat.card_congr (reducedEquiv N).toEquiv, Nat.card_zmod]

/-! ## 2. Frobenius = idele `p` on the fibre -/

/-- Exponential `ℤ/N → μ_N`, `u ↦ ζ^u`. -/
def expZ {R : Type*} [Monoid R] {N : ℕ} (ζ : R) (u : ZMod N) : R := ζ ^ u.val

lemma pow_mod_of_pow_eq_one {R : Type*} [Monoid R] {ζ : R} {N : ℕ} (h : ζ ^ N = 1) (a : ℕ) :
    ζ ^ a = ζ ^ (a % N) := by
  conv_lhs => rw [← Nat.mod_add_div a N, pow_add, pow_mul, h, one_pow, mul_one]

/-- `expZ` is a monoid map (multiplicative ↔ additive): `ζ^{u+v} = ζ^u ζ^v`. -/
theorem expZ_add {R : Type*} [Monoid R] {N : ℕ} [NeZero N] {ζ : R} (h : ζ ^ N = 1)
    (u v : ZMod N) : expZ ζ (u + v) = expZ ζ u * expZ ζ v := by
  unfold expZ
  rw [ZMod.val_add, ← pow_mod_of_pow_eq_one h, pow_add]

/-- **Frobenius = multiplication by `p` on the fibre.** In a commutative ring of characteristic
`p`, for `ζ` with `ζ^N = 1`, `Frob_p (ζ^u) = ζ^{p·u}`. -/
theorem frobenius_expZ {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    {N : ℕ} [NeZero N] {ζ : R} (h : ζ ^ N = 1) (u : ZMod N) :
    frobenius R p (expZ ζ u) = expZ ζ ((p : ZMod N) * u) := by
  unfold expZ
  rw [frobenius_def, ← pow_mul, ZMod.val_mul, ZMod.val_natCast, ← pow_mod_of_pow_eq_one h,
    pow_mod_of_pow_eq_one h (u.val * p), pow_mod_of_pow_eq_one h ((p % N) * u.val)]
  congr 1
  rw [Nat.mod_mul_mod, mul_comm]

/-- For a primitive `N`-th root, `expZ` is injective, so Frobenius on `μ_N = ⟨ζ⟩` is
*conjugate* to `u ↦ p·u` on `ℤ/N`. -/
theorem expZ_injective {R : Type*} [CommMonoid R] {N : ℕ} [NeZero N] {ζ : R}
    (hζ : IsPrimitiveRoot ζ N) : Function.Injective (expZ (N := N) ζ) := by
  intro u v huv
  unfold expZ at huv
  exact ZMod.val_injective N (hζ.pow_inj (ZMod.val_lt u) (ZMod.val_lt v) huv)

/-- Frobenius orbits on `μ_N` correspond to orbits of `⟨p⟩ ⊂ (ℤ/N)^×` on `ℤ/N`:
iterating, `Frob^k (ζ^u) = ζ^{p^k u}`. -/
theorem frobenius_iterate_expZ {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    {N : ℕ} [NeZero N] {ζ : R} (h : ζ ^ N = 1) (k : ℕ) (u : ZMod N) :
    (frobenius R p)^[k] (expZ ζ u) = expZ ζ ((p : ZMod N) ^ k * u) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, frobenius_expZ p h, ih, pow_succ, mul_assoc]

/-- The primitive orbits seen by the fibre `ℤ/N` are exactly the primes whose idele acts
non-invertibly: for `p` prime, `×p` is not a unit of `ℤ/N` iff `p ∈ supp N`. -/
theorem not_isUnit_iff_mem_primeFactors (N : ℕ) (hN : N ≠ 0) {p : ℕ} (hp : p.Prime) :
    ¬ IsUnit (p : ZMod N) ↔ p ∈ N.primeFactors := by
  rw [ZMod.isUnit_prime_iff_not_dvd hp, not_not, Nat.mem_primeFactors]
  exact ⟨fun h => ⟨hp, h, hN⟩, fun h => h.2.1⟩

/-! ## 3. abc-shaped corollary (easy direction only) -/

/-- For positive `a b c`, the primitive orbit trace over `supp(abc)` is at most the iterate trace,
which equals `log a + log b + log c`; and `log c ≤ log(abc)`. This is the easy half:
`log rad(abc) ≤ log(abc)`; the abc conjecture is the reverse inequality up to `(1+ε)`. -/
theorem abc_easy (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.log (rad (a * b * c)) ≤ ∑ d ∈ (a * b * c).divisors, Λ d ∧
    ∑ d ∈ (a * b * c).divisors, Λ d = Real.log a + Real.log b + Real.log c ∧
    Real.log c ≤ ∑ d ∈ (a * b * c).divisors, Λ d := by
  have hN : a * b * c ≠ 0 := by positivity
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have hsum : ∑ d ∈ (a * b * c).divisors, Λ d = Real.log a + Real.log b + Real.log c := by
    rw [iterate_trace, Nat.cast_mul, Nat.cast_mul, Real.log_mul (mul_ne_zero ha' hb') hc',
      Real.log_mul ha' hb']
  refine ⟨primitive_le_iterate _ hN, hsum, ?_⟩
  rw [hsum]
  have : 0 ≤ Real.log a := Real.log_natCast_nonneg a
  have : 0 ≤ Real.log b := Real.log_natCast_nonneg b
  linarith

/-- The abc statement in orbit language (a `Prop`, not proved): iterate trace of `c` is bounded
by `(1+ε)` times the primitive trace of `abc`, plus a constant. -/
def OrbitABC : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    ∑ d ∈ c.divisors, Λ d ≤ (1 + ε) * ∑ p ∈ (a * b * c).primeFactors, Λ p + C

/-- `OrbitABC` is literally the abc conjecture `c ≤ K_ε rad(abc)^{1+ε}` in log form. -/
theorem orbitABC_iff :
    OrbitABC ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c →
      Nat.Coprime a b → Real.log c ≤ (1 + ε) * Real.log (rad (a * b * c)) + C := by
  unfold OrbitABC
  simp only [iterate_trace, primitive_trace_eq_vonMangoldt]

end OrbitFrobenius

#print axioms OrbitFrobenius.iterate_trace
#print axioms OrbitFrobenius.primitive_trace
#print axioms OrbitFrobenius.primitive_le_iterate
#print axioms OrbitFrobenius.isNilpotent_iff
#print axioms OrbitFrobenius.ker_castHom_eq_nilradical
#print axioms OrbitFrobenius.card_reduced
#print axioms OrbitFrobenius.frobenius_expZ
#print axioms OrbitFrobenius.expZ_injective
#print axioms OrbitFrobenius.frobenius_iterate_expZ
#print axioms OrbitFrobenius.not_isUnit_iff_mem_primeFactors
#print axioms OrbitFrobenius.abc_easy
#print axioms OrbitFrobenius.orbitABC_iff
