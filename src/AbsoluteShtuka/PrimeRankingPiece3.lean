import AbsoluteShtuka.PrimeRanking

/-!
# Piece 3 (compatibility) on the bad-prime example

Piece 3a of the candidate definition says: off the ranking divisor, reduction mod `p` commutes with the lattice
operations. On the Sylvester pair `U = u₁·ℤ[X]_{<2}`, `U' = u₂·ℤ[X]_{<3}` (rows of `syl`), the global sum is
all of `ℤ⁵` up to index `11`. Reduction mod `p` of the rows spans `(ZMod p)⁵` (sum commutes with reduction)
**iff `p ≠ 11`**, i.e. iff `p` is outside the support of the classical divisor (`classicalDefect_ne_zero_iff`).
-/

namespace AbsoluteShtuka.PrimeRanking

theorem syl_map_det (p : ℕ) : (syl.map (Int.castRingHom (ZMod p))).det = 11 := by
  have h := congrArg (Int.castRingHom (ZMod p)) syl_det
  rw [RingHom.map_det] at h
  simpa using h

/-- The reduced Sylvester rows span `(ZMod p)⁵` exactly when `p ≠ 11`. -/
theorem reduction_faithful_iff (p : ℕ) [hp : Fact p.Prime] :
    IsUnit (syl.map (Int.castRingHom (ZMod p))) ↔ p ≠ 11 := by
  rw [Matrix.isUnit_iff_isUnit_det, syl_map_det, isUnit_iff_ne_zero]
  have h11 : Nat.Prime 11 := by norm_num
  constructor
  · intro h heq
    apply h
    have : ((11 : ℕ) : ZMod p) = 0 := by rw [← heq]; exact ZMod.natCast_self p
    exact_mod_cast this
  · intro hne h0
    have h' : ((11 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    have hdvd : p ∣ 11 := (ZMod.natCast_eq_zero_iff 11 p).1 h'
    exact hne ((Nat.prime_dvd_prime_iff_eq hp.out h11).1 hdvd)

/-- Piece 3a ⇔ piece 2 on the example: reduction is faithful at `p` iff `p` is unranked. -/
theorem faithful_iff_unranked (ℓ : Nat.Primes) :
    (haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩; IsUnit (syl.map (Int.castRingHom (ZMod (ℓ : ℕ))))) ↔
      classicalDefect ℓ = 0 := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rw [reduction_faithful_iff]
  constructor
  · intro h
    by_contra h0
    exact h ((classicalDefect_ne_zero_iff ℓ).1 h0)
  · intro h0 heq
    exact ((classicalDefect_ne_zero_iff ℓ).2 heq) h0

end AbsoluteShtuka.PrimeRanking
