import AbsoluteShtuka.Chain.S03WittDerivative
import AbsoluteShtuka.Proof.Criterion

/-!
# Step 4. The prime-vanishing criterion: the interface

*Human proof §4.* The two halves of the proof meet in one proposition: a good prime exists for the
prime-vanishing criterion, with thresholds `F` depending only on the shape of the data.

`CriterionBudget F` is the release's `UniformCriterionBudget IntegerPrimeVanishingCriterion F`. Steps 6–11 produce
it; step 5 consumes it.
-/

namespace AbsoluteShtuka.Chain
open AbsoluteShtuka.Proof

/-- The interface between the geometry half and the abc half. -/
abbrev Interface (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := CriterionBudget F

/-- **Step 4.** The coprime-divisor budget gives the integer budget (release `constantHInProof`). -/
theorem step4_criterionBudget_of_coprime :
    ∀ F, CoprimeCriterionBudget F → CriterionBudget (Arithmetic.RationalAbc.arithmeticInProof_16 F) :=
  criterionBudget_of_coprime

end AbsoluteShtuka.Chain
