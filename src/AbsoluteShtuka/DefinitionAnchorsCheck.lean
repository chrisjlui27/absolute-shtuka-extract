import AbsoluteShtuka.WittPoleLaw
import AbsoluteShtuka.LiftInfimum
import AbsoluteShtuka.DefinitionCoreOfRelease
import AbsoluteShtuka.LiftInfimumMerged
import AbsoluteShtuka.WittPoleLawTie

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

-- Dec 25, gaps closed. The merged (Laurent polynomial) form of the lift infimum, with its hypothesis.
#check @LiftInfimum.MonomialLift.exists_merged_le
#check @LiftInfimum.sInf_mergedCostSet_eq
#check @LiftInfimum.sInfLog_le_of_mem_mergedCostSet

#print axioms LiftInfimum.MonomialLift.exists_merged_le
#print axioms LiftInfimum.sInf_mergedCostSet_eq
#print axioms LiftInfimum.sInfLog_le_of_mem_mergedCostSet

-- One pole law for the shift derivation and the first Witt coordinate.
#check @WittPoleLawTie.pole_law_of_twisted
#check @WittPoleLawTie.pole_law_of_twisted_of_cast
#check @WittDerivative.ShiftDerivation.pole_law
#check @WittDerivative.ShiftDerivation.pole_law_of_dvd
#check @WittPoleLawTie.coeff_one_twisted
#check @WittPoleLawTie.witt_pole_law

#print axioms WittPoleLawTie.pole_law_of_twisted
#print axioms WittPoleLawTie.pole_law_of_twisted_of_cast
#print axioms WittDerivative.ShiftDerivation.pole_law
#print axioms WittDerivative.ShiftDerivation.pole_law_of_dvd
#print axioms WittPoleLawTie.witt_pole_law

-- P3 in the common core, hence for the release's GaussianFunctionalAxioms.
#check @DefinitionCore.ColumnRules.submodular
#print axioms DefinitionCore.ColumnRules.submodular
#print axioms DefinitionCore.HeightCore.submodular_global
#print axioms DefinitionCore.HeightCore.submodular_atPrime
#check @AbsoluteShtuka.DefinitionCoreOfRelease.submodular_global
#check @AbsoluteShtuka.DefinitionCoreOfRelease.submodular_atPrime
#print axioms AbsoluteShtuka.DefinitionCoreOfRelease.submodular_global
#print axioms AbsoluteShtuka.DefinitionCoreOfRelease.submodular_atPrime
