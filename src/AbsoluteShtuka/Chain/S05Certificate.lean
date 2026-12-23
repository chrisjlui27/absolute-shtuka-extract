import AbsoluteShtuka.Chain.S04Criterion
import AbsoluteShtuka.Proof.Certificate

/-!
# Step 5. The certificate contradiction

*Human proof §5.* Count (an auxiliary polynomial in Witt digits), eliminate (step 3, to a binary form `h` of degree
`≤ κ`), Taylor-split, and use the Bézout certificate `(X₁(X₀+X₁))^(2κ+1)`: it lies in the stage-2 null space for
`p > k`, yet is a unit at the encoded point (step 2). So a good prime (step 4) and a small radical cannot coexist.

Input: `CriterionBudget F`. Output: radical bounds above `radicalCutoff F j` for every `j ≥ 2`.
-/

namespace AbsoluteShtuka.Chain
open AbsoluteShtuka.Proof

/-- **Step 5.** A criterion budget gives the radical bound above its cutoff, for every `j ≥ 2`. -/
theorem step5_radicalBound_of_budget (F : ℕ → ℕ → ℕ → ℕ → ℕ) (hF : Interface F) :
    ∀ j, 2 ≤ j → RadicalBoundAbove j (radicalCutoff F j) :=
  radicalBound_of_budget F hF

end AbsoluteShtuka.Chain
