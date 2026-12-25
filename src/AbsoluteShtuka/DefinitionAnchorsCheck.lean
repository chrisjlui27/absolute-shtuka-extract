import AbsoluteShtuka.WittPoleLaw
import AbsoluteShtuka.LiftInfimum
import AbsoluteShtuka.DefinitionCoreOfRelease

/-! Axiom report for the Lean anchors of the reworded Definition that live on the archive tree
(Dec 25 2026): the pole law at Witt length 2 and the lift-infimum form of `sInfLog`. -/

open AbsoluteShtuka

#check @WittPoleLaw.mul_coeff_one
#check @WittPoleLaw.pole_law
#check @WittPoleLaw.exists_cofactor
#check @WittPoleLaw.pole_law_of_dvd
#check @WittPoleLaw.wittDlog_chart

#print axioms WittPoleLaw.mul_coeff_one
#print axioms WittPoleLaw.pole_law
#print axioms WittPoleLaw.exists_cofactor
#print axioms WittPoleLaw.pole_law_of_dvd
#print axioms WittPoleLaw.wittDlog_chart

#check @LiftInfimum.sInfLog_eq_sInf_lift
#check @LiftInfimum.costSet_smul_prime
#check @LiftInfimum.exists_lift_add

#print axioms LiftInfimum.sInfLog_eq_sInf_lift
#print axioms LiftInfimum.costSet_smul_zpow
#print axioms LiftInfimum.costSet_smul_prime
#print axioms LiftInfimum.exists_lift_add

-- Common core of the two height data: the map from the release's `GaussianFunctionalAxioms`.
#check @DefinitionCore.HeightCore
#check @AbsoluteShtuka.DefinitionCoreOfRelease.columnRules
#check @AbsoluteShtuka.DefinitionCoreOfRelease.heightCore

#print axioms DefinitionCore.HeightCore.loss_fromBlocks
#print axioms AbsoluteShtuka.DefinitionCoreOfRelease.columnRules
#print axioms AbsoluteShtuka.DefinitionCoreOfRelease.heightCore
