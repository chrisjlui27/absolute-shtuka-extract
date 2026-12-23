import AbsoluteShtuka.Chain.S08DualNumber
import P.Framework.TensorValuations.DyadicCycleApproximation.HspanCond2

/-!
# Step 9. The dyadic cycle lower bound (LB)

*Human proof §8.* LB: there are `δ > 0` and `C` such that, for infinitely many `N`, no family of at most `2^(δN)`
square terms approximates `2^(−CN)·E_N` mod `ℤ` within `2^(−2CN)`.

If LB fails, both (H1) and (H2) hold (release `ForAllDataTranscendentalCondition.permCondition` and `hspanCond_2`),
which step 8 forbids. This is the release's `dyadicCycleLowerBound` with its `dualNumber_3` replaced by step 8.
-/

namespace AbsoluteShtuka.Chain
open ArithmeticProofFramework ArithmeticProofFramework.DyadicCycleBound

/-- The tensor lower bound LB. -/
abbrev LowerBound : Prop := DyadicCycleLowerBound

/-- Without LB, crossing is cheap. -/
theorem cheapCrossing_of_not_lowerBound (h : ¬ LowerBound) : CheapCrossing :=
  ForAllDataTranscendentalCondition.permCondition h

/-- Without LB, routing is cheap. -/
theorem cheapRouting_of_not_lowerBound (h : ¬ LowerBound) : CheapRouting :=
  ForAllDataTranscendentalCondition.hspanCond_2 h

/-- **Step 9.** Any proof that cheap crossing and routing are incompatible gives LB. -/
theorem step9_lowerBound_of (h8 : CheapCrossing → CheapRouting → False) : LowerBound :=
  Classical.byContradiction fun h =>
    h8 (cheapCrossing_of_not_lowerBound h) (cheapRouting_of_not_lowerBound h)

/-- LB, from step 8. -/
theorem lowerBound : LowerBound := step9_lowerBound_of step8_dualNumber

end AbsoluteShtuka.Chain
