import P.AbcPolynomialMethod.TowerConstants.AbcInequality
import P.AbcPolynomialMethod.AbcOverRationals.EncodingVar
import P.AbcPolynomialMethod.AbcOverRationals.TripleLogb
import P.AbcPolynomialMethod.ExplicitBoundsAssembly.ExpNatCastLeFourPow

/-!
# §1 The statement and its reduction to a radical bound

Readable proof, §1 "Statement and reduction to a radical bound".

The theorem is full effective abc: for every `n`, every coprime `a + b = c` satisfies
`c ≤ tower 3 (12n + 90) · rad(abc)^(1 + 1/(n+1))`. The proof never touches this form directly. It proves, for each
`j ≥ 2`, a *radical bound above a cutoff*: once `log c ≥ B_j`, `(1 − 1/j) log c < log rad(abc)`. The elementary
step `radicalBounds_give_abc` turns those into the inequality, and the constants module checks that the cutoffs
`B_j` stay below `tower 2 (12j + 65)`.

| readable name | release name |
|---|---|
| `radical` | `AbcStatement.naturalRadical` |
| `tower` | `AbcStatement.tower` |
| `AbcInequality` | `AbcStatement.AbcInequality` |
| `LogRadicalBound` | `AbcStatement.LogarithmicRadicalBound` |
| `RadicalBoundAbove` | `Arithmetic.RationalAbc.LogRadicalBoundAbove` |
| `RadicalBoundsGiveAbc` | `Arithmetic.RationalAbc.NaturalInequalityAtOfLogRadicalBound` |
| `radicalBounds_give_abc` | `ExplicitBounds.EffectiveInequalities.RationalAbc.abc_of_logRadicalBoundAbove` |
-/

namespace AbsoluteShtuka.Proof

/-- The radical: the product of the distinct primes dividing `n`. Equal to Mathlib's
`UniqueFactorizationMonoid.radical` (`AbsoluteShtuka.Bridges`). -/
abbrev radical (n : ℕ) : ℕ := AbcStatement.naturalRadical n

/-- The tower of twos: `tower 0 x = x`, `tower (h+1) x = 2 ^ tower h x`. -/
abbrev tower (h x : ℕ) : ℕ := AbcStatement.tower h x

/-- **Effective abc**, the statement proved: for every `n`, coprime positive `a + b = c` satisfy
`c ≤ tower 3 (12n + 90) · rad(abc)^(1 + 1/(n+1))`. -/
abbrev AbcInequality : Prop := AbcStatement.AbcInequality

/-- The same statement, unfolded. -/
theorem abcInequality_iff : AbcInequality ↔ ∀ n a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ (AbcStatement.tower 3 (12 * n + 90) : ℕ) * (AbcStatement.naturalRadical (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) :=
  Iff.rfl

/-- The logarithmic form obtained on the way: `log c − log rad(abc) ≤ 12 log c / (log₂ log₂ log₂ c − 78)`. -/
abbrev LogRadicalBound : Prop := AbcStatement.LogarithmicRadicalBound

/-- **Radical bound above a cutoff.** `RadicalBoundAbove j B`: every coprime `a + b = c` with `log c ≥ B` has
`(1 − 1/j) log c < log rad(abc)`. This is what the certificate argument proves (§5), for each `j ≥ 2`. -/
abbrev RadicalBoundAbove (j B : ℕ) : Prop := Arithmetic.RationalAbc.LogRadicalBoundAbove j B

/-- The elementary reduction: a radical bound with exponent `1 − 1/(n+2)` above a cutoff `B ≤ tower 2 x` gives abc
with exponent `1 + 1/(n+1)` and constant `tower 3 (x+1)`. -/
abbrev RadicalBoundsGiveAbc : Prop := Arithmetic.RationalAbc.NaturalInequalityAtOfLogRadicalBound

theorem radicalBounds_give_abc : RadicalBoundsGiveAbc :=
  ExplicitBounds.EffectiveInequalities.RationalAbc.abc_of_logRadicalBoundAbove

end AbsoluteShtuka.Proof
