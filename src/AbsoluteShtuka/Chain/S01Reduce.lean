import AbsoluteShtuka.Proof.Statement

/-!
# Step 1. Reduce abc to a radical bound

*Human proof §1.* abc with exponent `1 + 1/(n+1)` follows once
`log rad(abc) > (1 − 1/j) · log c` holds for every coprime `a + b = c` with `log c` above a cutoff `B_j`,
and the cutoffs grow at most like a tower.

Input: radical bounds above cutoffs (`RadicalBoundAbove j B_j`, produced by step 5).
Output: `AbcInequality`.
-/

namespace AbsoluteShtuka.Chain
open AbsoluteShtuka.Proof

/-- The effective abc inequality, the statement the chain ends in. -/
abbrev AbcInequality : Prop := Proof.AbcInequality

/-- `log c ≥ B ⇒ (1 − 1/j) log c < log rad(abc)`. -/
abbrev RadicalBoundAbove (j B : ℕ) : Prop := Proof.RadicalBoundAbove j B

/-- **Step 1.** Radical bounds above tower-bounded cutoffs give abc (release `abc_of_logRadicalBoundAbove`). -/
theorem step1_radicalBounds_give_abc : RadicalBoundsGiveAbc := radicalBounds_give_abc

end AbsoluteShtuka.Chain
