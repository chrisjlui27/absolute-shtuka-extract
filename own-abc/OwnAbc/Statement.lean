import Mathlib

/-!
# The statement, in our own words (Mathlib only)

Status: **ours** (definitions only).

These are the words the abc statement is made of: the radical, the tower of twos, the effective abc inequality,
and the "radical bound above a cutoff" that the proof actually establishes level by level. They are written here
without importing anything from Alpöge's release, so that the modules of ours which only need them (step 1, the
grouping lemma) build against Mathlib alone. `OwnAbc.Bridge` checks by `rfl` that each one is literally the
release's definition, so our theorems about them are theorems about the release's statement.
-/

namespace OwnAbc

/-- The radical: product of the distinct primes dividing `m` (so `rad 0 = 1`). -/
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- The tower of twos: `tower 0 x = x`, `tower (h + 1) x = 2 ^ tower h x`. -/
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

/-- abc with exponent `1 + ε` and constant `K`. -/
def AbcAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + ε)

/-- **Effective abc** as Alpöge's release states it: exponent `1 + 1/(n+1)`, constant `tower 3 (12n + 90)`. -/
def AbcInequality : Prop := ∀ n : ℕ, AbcAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)

/-- **Radical bound above a cutoff.** Every coprime `a + b = c` with `log c ≥ B` has
`(1 − 1/j) log c < log rad(abc)`. -/
def RadicalBoundAbove (j B : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → B ≤ Real.log c →
    (1 - 1 / j) * Real.log c < Real.log (rad (a * b * c))

lemma rad_pos (m : ℕ) : 0 < rad m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

end OwnAbc
