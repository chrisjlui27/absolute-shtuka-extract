import Compression.Main

/-!
# Step 8. Cheap crossing and cheap routing are incompatible (`dualNumber_3`)

*Human proof §8.* Assume (H1) the crossing tensor `E_N` has a cheap dyadic approximation mod `ℤ` by square terms,
and (H2) every permutation of `𝔽₂^k` is cheaply routed by sign networks. Then square networks simulate small
sum-product circuits (compression, the release's combinatorics), which write `½·I mod ℤ` as a low-rank, small-height
matrix; the parity rank lemma `N ≤ rank · (h + log₂ N + 8)` forbids that.

Here the compression half is the release's own proof cut one line before its parity step, and the parity half is
`DualNumber3` (Mathlib only, valid at every prime). The release's parity lemmas (`accAcc`, `cardLeRank_2`,
`oneLeDet`) and its `dualNumber_3` are not used. Packages `compression/` and `dualnumber3/`, PRs 10 and 16.
-/

namespace AbsoluteShtuka.Chain
open ArithmeticProofFramework.DyadicCycleBound

/-- (H1) cheap crossing. -/
abbrev CheapCrossing : Prop := PermCondition_2

/-- (H2) cheap Cayley routing. -/
abbrev CheapRouting : Prop := SubmoduleSpanCondition_8

/-- **Step 8.** Cheap crossing and cheap routing cannot both hold. -/
theorem step8_dualNumber : CheapCrossing → CheapRouting → False := Compression.dualNumber_3

end AbsoluteShtuka.Chain
