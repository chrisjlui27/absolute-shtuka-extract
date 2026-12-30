import OwnAbc.S09Step
import AbsoluteShtuka.Chain.S09LowerBound

/-!
# Step 9: the imported inputs, proved by the release

Not ours: each theorem below is a one-line call of a release theorem, so the imports of `step9_own` are visible.
-/

namespace OwnAbc.Step9
open ArithmeticProofFramework ArithmeticProofFramework.DyadicCycleBound ArithmeticProofFramework.ForAllDataTranscendentalCondition

theorem duality_release : Duality memC := fun _S _T hT h0 h => MemExpCondition.expBound_12 hT h0 h

theorem fourPointFlat_release : FourPointFlat memC := fun h => h.finsuppEqAdd

theorem rerouting_release : Rerouting := notPosHdiam

theorem routing_release : Routing := hspanCond

/-- LB with our step 9 and the release's inputs and step 8 (ours modulo the four named imports). -/
theorem lowerBound_own : DyadicCycleLowerBound :=
  step9_own duality_release fourPointFlat_release rerouting_release routing_release AbsoluteShtuka.Chain.step8_dualNumber

end OwnAbc.Step9
