/-
# The three gaps to Scholze's shtuka: what compiles

Dec 25 2026. Companion to `research/shtuka-gaps/shtuka-gaps-memo.md`.

Setting: the legged object is the projective line over `ℤ` with the three fixed legs
`0, 1, ∞` and the moving leg `λ = a/c`, together with the power maps `ψⁿ : u ↦ uⁿ`
(the Λ-structure of the toric line).  Everything below uses Mathlib only.

* Gap 1 (global object with legs): the power maps form one commuting family over `ℤ`
  (`psi_comp`), each `ψᵖ` reduces to Frobenius mod `p` (`psi_eq_frobenius`), the legs
  `0, 1` are fixed by every `ψⁿ` over `ℤ` and the moving leg is fixed mod `p`
  (`leg_fixed_mod_p`).
* Gap 3 (Kodaira–Spencer): the reflection `u ↦ 1 - u` commutes with `ψᵖ` mod `p`
  (`reflection_commutes_mod_p`) but not mod `p²` (`reflection_not_commute_mod_sq`), and
  no polynomial log-Frobenius lift of `(ℙ¹, {0,1,∞})` exists mod `p²`
  (`no_log_frobenius_lift`).  This non-vanishing obstruction is the local
  Kodaira–Spencer class.
* Gap 2 (leg at ∞): at the archimedean place the power maps extend to the flow
  `u ↦ uᵗ`, which scales the contact with the legs `0, ∞` (`log_abs_pow`), and the
  infinitesimal commutator of the flow with the reflection is minus the binary entropy
  (`flow_reflection_commutator`).  At the leg `1` the finite places do not scale
  either: lifting-the-exponent (`contact_one_leg`).
-/
import Mathlib

open Polynomial

namespace ShtukaGaps

/-! ## Gap 1: the power maps, one family over ℤ -/

/-- The power maps compose: `ψᵐ ∘ ψⁿ = ψᵐⁿ` (as substitutions in any commutative ring). -/
theorem psi_comp {R : Type*} [CommRing R] (m n : ℕ) :
    ((X : R[X]) ^ m).comp ((X : R[X]) ^ n) = X ^ (m * n) := by
  rw [X_pow_comp, ← pow_mul, mul_comm]

/-- The power maps commute with each other. -/
theorem psi_commute {R : Type*} [CommRing R] (m n : ℕ) :
    ((X : R[X]) ^ m).comp ((X : R[X]) ^ n) = ((X : R[X]) ^ n).comp ((X : R[X]) ^ m) := by
  rw [psi_comp, psi_comp, mul_comm]

/-- Mod `p`, pulling back along `ψᵖ` is the Frobenius: `f(uᵖ) = f(u)ᵖ` in `𝔽_p[u]`. -/
theorem psi_eq_frobenius (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X]) :
    f.comp ((X : (ZMod p)[X]) ^ p) = f ^ p := by
  rw [← expand_eq_comp_X_pow, ZMod.expand_card]

/-- The legs `0` and `1` are fixed by every power map over any ring. -/
theorem legs_fixed {R : Type*} [CommRing R] (n : ℕ) (hn : n ≠ 0) :
    (0 : R) ^ n = 0 ∧ (1 : R) ^ n = 1 :=
  ⟨zero_pow hn, one_pow n⟩

/-- The moving leg is fixed by `ψᵖ` after reduction mod `p` (Fermat). -/
theorem leg_fixed_mod_p (p : ℕ) [Fact p.Prime] (x : ZMod p) : x ^ p = x :=
  ZMod.pow_card x

/-! ## Gap 3: the Kodaira–Spencer obstruction at every prime -/

/-- Mod `p` the reflection commutes with Frobenius: `(1 - u)ᵖ = 1 - uᵖ`. -/
theorem reflection_commutes_mod_p (p : ℕ) [hp : Fact p.Prime] :
    ((1 : (ZMod p)[X]) - X) ^ p = 1 - X ^ p := by
  rw [sub_pow_char, one_pow]

/-- Helper: the derivative of `(1 - X)ᵖ` at `0` is `-p`. -/
lemma deriv_one_sub_X_pow_eval_zero {R : Type*} [CommRing R] (p : ℕ) :
    (derivative (((1 : R[X]) - X) ^ p)).eval 0 = -(p : R) := by
  rcases p with - | k
  · simp
  · simp [derivative_pow, derivative_sub]

/-- Helper: the derivative of `C a - C b * Xᵖ` at `0` vanishes for `p ≥ 2`. -/
lemma deriv_affine_X_pow_eval_zero {R : Type*} [CommRing R] (p : ℕ) (hp : 2 ≤ p)
    (a b : R) : (derivative (C a - C b * X ^ p)).eval 0 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
  simp [derivative_mul]

/-- `p` is not zero in `ℤ/p²`. -/
lemma natCast_ne_zero_sq (p : ℕ) [hp : Fact p.Prime] : (p : ZMod (p ^ 2)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have h1 := Nat.le_of_dvd hp.out.pos h
  have h2 : p < p ^ 2 := by
    have := hp.out.two_le
    nlinarith
  omega

/-- Mod `p²` the reflection does not commute with `ψᵖ`: `(1 - u)ᵖ ≠ 1 - uᵖ`.
The difference is `p` times the Witt carry polynomial. -/
theorem reflection_not_commute_mod_sq (p : ℕ) [hp : Fact p.Prime] :
    ((1 : (ZMod (p ^ 2))[X]) - X) ^ p ≠ 1 - X ^ p := by
  intro h
  have h1 := congrArg (fun f => (derivative f).eval 0) h
  rw [deriv_one_sub_X_pow_eval_zero] at h1
  have h2 := deriv_affine_X_pow_eval_zero (R := ZMod (p ^ 2)) p hp.out.two_le 1 1
  simp only [map_one, one_mul] at h2
  rw [h2, neg_eq_zero] at h1
  exact natCast_ne_zero_sq p h1

/-- **No log-Frobenius lift of `(ℙ¹, {0, 1, ∞})` mod `p²`.**  A lift of Frobenius that
pulls back each leg to `p` times itself must be `u ↦ α uᵖ` (legs `0, ∞`) and satisfy
`1 - α uᵖ = β (1 - u)ᵖ` (leg `1`) with `α, β` units.  No such pair exists. -/
theorem no_log_frobenius_lift (p : ℕ) [hp : Fact p.Prime] :
    ¬ ∃ α β : (ZMod (p ^ 2))ˣ,
      (1 : (ZMod (p ^ 2))[X]) - C (α : ZMod (p ^ 2)) * X ^ p =
        C (β : ZMod (p ^ 2)) * ((1 : (ZMod (p ^ 2))[X]) - X) ^ p := by
  rintro ⟨α, β, h⟩
  have h1 := congrArg (fun f => (derivative f).eval 0) h
  have hl := deriv_affine_X_pow_eval_zero (R := ZMod (p ^ 2)) p hp.out.two_le 1 α
  rw [map_one] at hl
  rw [hl, derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C,
    deriv_one_sub_X_pow_eval_zero] at h1
  have : (p : ZMod (p ^ 2)) = 0 := by
    have h3 : (β : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
      rw [mul_neg] at h1; exact neg_eq_zero.mp h1.symm
    simpa using congrArg (fun x => (↑β⁻¹ : ZMod (p ^ 2)) * x) h3
  exact natCast_ne_zero_sq p this

/-- In contrast, the two-leg pair `(ℙ¹, {0, ∞})` has the toric lift `u ↦ uᵖ`, which
fixes `0` and pulls `0` back to `p·0` over every ring. -/
theorem toric_lift_exists {R : Type*} [CommRing R] (p : ℕ) (hp : p ≠ 0) :
    ((X : R[X]) ^ p).eval 0 = 0 := by
  simp [zero_pow hp]

/-! ## Gap 2: the archimedean place -/

/-- The flow `u ↦ uᵗ` (and each power map) scales the archimedean contact with the
legs `0, ∞`: `log |λⁿ| = n log |λ|`. -/
theorem log_abs_pow (x : ℝ) (n : ℕ) : Real.log |x ^ n| = n * Real.log |x| := by
  rw [abs_pow, Real.log_pow]

/-- The same scaling at a finite place: `v_p(λⁿ) = n v_p(λ)`. -/
theorem padicVal_pow (p : ℕ) [Fact p.Prime] (x : ℚ) (n : ℕ) :
    padicValRat p (x ^ n) = n * padicValRat p x :=
  padicValRat.pow (p := p) x

/-- At the leg `1` the power map does **not** scale the finite contact: for `p` odd,
`p ∣ x - 1`, the contact of `xⁿ` with `1` is the contact of `x` plus `v_p(n)`
(lifting the exponent).  So `ψᵖ` adds `1` where Frobenius would multiply by `p`. -/
theorem contact_one_leg (p : ℕ) (hp : p.Prime) (hp1 : Odd p) {x : ℤ}
    (hxy : (p : ℤ) ∣ x - 1) (n : ℕ) :
    emultiplicity (p : ℤ) (x ^ n - 1) =
      emultiplicity (p : ℤ) (x - 1) + emultiplicity p n := by
  have hx : ¬ (p : ℤ) ∣ x := by
    intro h
    have : (p : ℤ) ∣ 1 := by
      have := dvd_sub h hxy
      simpa using this
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  have := Int.emultiplicity_pow_sub_pow hp hp1 hxy hx n
  simpa using this

/-- **The archimedean Kodaira–Spencer value is the entropy.**  The infinitesimal
commutator at `t = 1` of the flow `u ↦ uᵗ` with the reflection `u ↦ 1 - u`, i.e. the
derivative of `uᵗ + (1 - u)ᵗ - 1` at `t = 1`, equals minus the binary entropy. -/
theorem flow_reflection_commutator {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    HasDerivAt (fun t : ℝ => u ^ t + (1 - u) ^ t - 1) (-Real.binEntropy u) 1 := by
  have hA := (Real.hasStrictDerivAt_const_rpow h0 1).hasDerivAt
  have hB := (Real.hasStrictDerivAt_const_rpow (sub_pos.mpr h1) 1).hasDerivAt
  have := (hA.add hB).sub_const 1
  convert this using 1
  rw [Real.rpow_one, Real.rpow_one, Real.binEntropy, Real.log_inv, Real.log_inv]
  ring

/-- The finite-place counterpart (Leinster's entropy mod `p`): the failure of the
`p`-derivation `δ(a) = (a - aᵖ)/p` to be additive is an integer, because
`(a + b)ᵖ ≡ aᵖ + bᵖ mod p`. -/
theorem carry_integral (p : ℕ) [hp : Fact p.Prime] (a b : ℤ) :
    (p : ℤ) ∣ (a + b) ^ p - a ^ p - b ^ p := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [add_pow_char]
  ring

end ShtukaGaps
