import Mathlib

/-!
# A bad admissible prime: `p = 11` for `u₁ = X³ - X² - X - 1`, `u₂ = X² + X - 1`

Research example (bad-primes-n2). The two stage polynomials
`u₁ = X³ - X² - X - 1` and `u₂ = X² + X - 1` have resultant `11`, with the explicit Bézout certificate

  `(2X² + X - 6) · u₂ - (2X + 5) · u₁ = 11`   (checked here by `ring`).

So `11` is the only prime at which they can have a common root, and they do: `7` is a common root mod `11`.
At the integer point `z = 10^6` both values are units mod `11` (`u₁(z) ≡ 9`, `u₂(z) ≡ 1`) and coprime.
So `p = 11` is "admissible" (it divides neither value) yet sits at a common root of the reductions.

**Open, not attempted here:** that the prime-vanishing criterion actually *fails* at `p = 11` for a concrete
instance built from these data. This file only proves the arithmetic facts above.
-/

noncomputable section
namespace AbsoluteShtuka.BadPrime

open Polynomial

/-- `u₁ = X³ - X² - X - 1`. -/
def u1 : ℤ[X] := X ^ 3 - X ^ 2 - X - 1

/-- `u₂ = X² + X - 1`. -/
def u2 : ℤ[X] := X ^ 2 + X - 1

/-- The Bézout certificate for `Res(u₁, u₂) = 11`. -/
theorem bezout : (2 * X ^ 2 + X - 6) * u2 - (2 * X + 5) * u1 = (11 : ℤ[X]) := by
  unfold u1 u2
  ring

/-- A common root of `u₁, u₂` in any commutative ring forces `11 = 0` there. -/
theorem eleven_eq_zero_of_common_root {R : Type*} [CommRing R] (x : R) (h1 : aeval x u1 = 0)
    (h2 : aeval x u2 = 0) : (11 : R) = 0 := by
  have h := congrArg (aeval x) bezout
  simp only [map_sub, map_mul, h1, h2, mul_zero, sub_self, map_ofNat] at h
  exact h.symm

/-- Hence the only prime at which `u₁` and `u₂` have a common root mod `p` is `11`. -/
theorem prime_eq_eleven_of_common_root (p : ℕ) [hp : Fact p.Prime] (x : ZMod p) (h1 : aeval x u1 = 0)
    (h2 : aeval x u2 = 0) : p = 11 := by
  have h : (11 : ZMod p) = 0 := eleven_eq_zero_of_common_root x h1 h2
  have h' : ((11 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  have hdvd : p ∣ 11 := (ZMod.natCast_eq_zero_iff 11 p).1 h'
  have h11 : Nat.Prime 11 := by norm_num
  exact (Nat.prime_dvd_prime_iff_eq hp.out h11).1 hdvd

/-- `7` is a root of `u₁` mod `11` (`343 - 49 - 7 - 1 = 286 = 11 · 26`). -/
theorem u1_root_seven : aeval (7 : ZMod 11) u1 = 0 := by
  simp only [u1, map_sub, map_pow, aeval_X, map_one]
  decide

/-- `7` is a root of `u₂` mod `11` (`49 + 7 - 1 = 55 = 11 · 5`). -/
theorem u2_root_seven : aeval (7 : ZMod 11) u2 = 0 := by
  simp only [u2, map_sub, map_add, map_pow, aeval_X, map_one]
  decide

/-- `u₁(10^6) = 999998999998999999`. -/
theorem u1_eval_z : u1.eval (1000000 : ℤ) = 999998999998999999 := by
  norm_num [u1]

/-- `u₂(10^6) = 1000000999999`. -/
theorem u2_eval_z : u2.eval (1000000 : ℤ) = 1000000999999 := by
  norm_num [u2]

/-- `u₁(10^6) ≡ 9 (mod 11)`. -/
theorem u1_eval_z_mod : u1.eval (1000000 : ℤ) % 11 = 9 := by
  rw [u1_eval_z]
  norm_num

/-- `u₂(10^6) ≡ 1 (mod 11)`. -/
theorem u2_eval_z_mod : u2.eval (1000000 : ℤ) % 11 = 1 := by
  rw [u2_eval_z]
  norm_num

/-- `u₁(10^6)` and `u₂(10^6)` are coprime. -/
theorem gcd_eval_z : Int.gcd (u1.eval (1000000 : ℤ)) (u2.eval (1000000 : ℤ)) = 1 := by
  rw [u1_eval_z, u2_eval_z]
  norm_num

/-- So `11` divides neither value at `z = 10^6`. -/
theorem eleven_not_dvd_eval_z :
    ¬ (11 : ℤ) ∣ u1.eval (1000000 : ℤ) ∧ ¬ (11 : ℤ) ∣ u2.eval (1000000 : ℤ) := by
  constructor
  · intro h
    have h0 : u1.eval (1000000 : ℤ) % 11 = 0 := Int.emod_eq_zero_of_dvd h
    rw [u1_eval_z_mod] at h0
    exact absurd h0 (by norm_num)
  · intro h
    have h0 : u2.eval (1000000 : ℤ) % 11 = 0 := Int.emod_eq_zero_of_dvd h
    rw [u2_eval_z_mod] at h0
    exact absurd h0 (by norm_num)

end AbsoluteShtuka.BadPrime
