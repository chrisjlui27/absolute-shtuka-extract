import AbsoluteShtuka.Chain.S09LowerBound
import AbsoluteShtuka.Existence.Equivalence

/-!
# Step 10. LB ⇔ a flat exists

*Human proof §8.* A flat is a monotone tensor valuation on the Euclidean plane whose 2-leg distances are Euclidean
distances: a planar (non-tree) point of Strassen's asymptotic spectrum. LB holds iff a flat exists, iff a 4-point
non-tree valuation exists, for either threshold class (`dyadicCycleLowerBound_tfae`, ours, PR 4). The flat's
pointwise-minimal version carries an `S`-adic Liouville inequality: the Liouville flat certificate.

Input: LB (step 9). Output: a Liouville flat certificate, consumed by step 11.
-/

namespace AbsoluteShtuka.Chain
open ArithmeticProofFramework

/-- A flat with its Liouville certificate. -/
abbrev FlatCertificate : Type 1 := LiouvilleFlatCertificate

/-- **Step 10 (equivalence).** LB holds iff a flat exists (ours; the hard theorem is not used). -/
theorem step10_lowerBound_iff_flat : LowerBound ↔ ∃ F : Flat, F.MemUnivCondition :=
  dyadicCycleLowerBound_iff_exists_flat

/-- **Step 10.** LB gives a Liouville flat certificate (release
`DyadicCycleLowerBound.nonempty_liouvilleFlatCertificate`). -/
theorem step10_flat_of_lowerBound (h : LowerBound) : Nonempty FlatCertificate :=
  h.nonempty_liouvilleFlatCertificate

end AbsoluteShtuka.Chain
