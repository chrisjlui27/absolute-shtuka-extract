import AbsoluteShtuka.Chain.S01Reduce
import AbsoluteShtuka.Proof.Encoding

/-!
# Step 2. A small radical becomes high multiplicity

*Human proof §2.* If `rad(abc)` is small, grouping the repeated prime powers of `a`, `b`, `c` gives an integer
point at which a few fixed factor polynomials take values with high multiplicities.

Input: a triple with small radical. Output: the encoding that step 5's certificate argument consumes.
-/

namespace AbsoluteShtuka.Chain
open AbsoluteShtuka.Proof

/-- **Step 2a.** Grouping prime powers under a radical bound (release `group_prime_powers_with_radical_bound`). -/
theorem step2_primePowerGrouping : PrimePowerGrouping := primePowerGrouping

/-- **Step 2b.** The small-radical encoding (release `smallRadicalEncoding_of_primePowerGrouping`). -/
theorem step2_smallRadicalEncoding : SmallRadicalEncoding := smallRadicalEncoding

end AbsoluteShtuka.Chain
