import OwnAbc.Abc
import OwnAbc.Audit
import OwnAbc.S10Split

/-! # Checks: axioms, and the closure audit of every "ours" step and every imported piece -/

-- the end result
#print axioms OwnAbc.abc
#print axioms OwnAbc.abc_of_datum

-- ours: each must list 0 repository theorems
#audit_ours OwnAbc.abc_of_radicalBound
#audit_ours OwnAbc.abc_of_radicalBounds
#audit_ours OwnAbc.primePowerGrouping
#audit_ours OwnAbc.smallRadicalEncoding
#audit_ours OwnAbc.encodingPolynomialsAdmissible
#audit_ours OwnAbc.Params.parametersAdmissible
#audit_ours OwnAbc.Count.countClosesAtLevel
#audit_ours OwnAbc.Bridge.countingFits
#audit_ours OwnAbc.ev_grpOver_wittVector
#audit_ours OwnAbc.contradiction
#audit_ours OwnAbc.criterion_mono
#audit_ours OwnAbc.radicalBound_of_budget
#audit_ours OwnAbc.Bridge.radicalBounds_give_abc
#audit_ours OwnAbc.Bridge.smallRadicalEncoding
#audit_ours OwnAbc.Bridge.encodingPolynomialsAdmissible
#audit_ours OwnAbc.Bridge.parametersAdmissible
#audit_ours OwnAbc.Cutoff.cutoff_le_tower
#audit_ours OwnAbc.Bridge.cutoff_le_tower
#audit_ours OwnAbc.Certificate.certificate
#audit_ours OwnAbc.Step4.criterionBudget_of_coprime
#audit_ours OwnAbc.Step3.root_count
#audit_ours OwnAbc.Step3.primeCharPCondition_64
#audit_ours OwnAbc.Step3.g1_of_elim
#audit_ours OwnAbc.Step3.e3_of
#audit_ours OwnAbc.Step3.slicing
#audit_ours OwnAbc.Step3.xi_comp
#audit_ours OwnAbc.Step3.extract
#audit_ours OwnAbc.Step3.graded
#audit_ours OwnAbc.Step3.closure_descent
#audit_ours OwnAbc.Step3.descent
#audit_ours OwnAbc.Step3.e2_of
#audit_ours OwnAbc.Step3.teichSum_coeff_one
#audit_ours OwnAbc.Step3.pow_identity
#audit_ours OwnAbc.Step3.input17
#audit_ours OwnAbc.Step5A.count_lt
#audit_ours OwnAbc.Step5A.siegel'
#audit_ours OwnAbc.Step5A.frame_own
#audit_ours OwnAbc.Step5A.chartImpl_own
#audit_ours OwnAbc.Step5A.existence_own
#audit_ours OwnAbc.Step5A.chartDiv_own
#audit_ours OwnAbc.Step5A.deriv_own
#audit_ours OwnAbc.Step5A.auxiliaryForm_own

-- imported: the size of what each brings in (repository theorems in its closure)
#audit_ours AbsoluteShtuka.Proof.countingFits
#audit_ours AbsoluteShtuka.Proof.cutoff_le_tower
#audit_ours AbsoluteShtuka.Proof.auxiliaryForm
#audit_ours AbsoluteShtuka.Proof.wittElimination
#audit_ours AbsoluteShtuka.Proof.stageSpaceNonzero
#audit_ours OwnAbc.Glue.split_mem
#audit_ours OwnAbc.Glue.grpOver_mem
#audit_ours OwnAbc.Glue.D_D_span
#audit_ours OwnAbc.Glue.D_mem_122
#audit_ours OwnAbc.Glue.sizeValue_own
#audit_ours OwnAbc.Proj.proj_own
#audit_ours OwnAbc.Proj.trdeg_own
#audit_ours OwnAbc.Proj.reduction_own
#audit_ours AbsoluteShtuka.Proof.certificate_mem_nullSpace
#audit_ours AbsoluteShtuka.Proof.wittInterpolation
#audit_ours OwnAbc.Step3.wittInterpolation_own
#audit_ours OwnAbc.Step3.wittElimination_own
#audit_ours OwnAbc.Step3.e1_own
#audit_ours OwnAbc.Step3.tau_own
#audit_ours OwnAbc.Box.box_division
#audit_ours OwnAbc.Box.box_division_bound
#audit_ours OwnAbc.Box.e1b
#audit_ours OwnAbc.Step3.e1_of
#audit_ours OwnAbc.E1a.monic_mem
#audit_ours OwnAbc.E1a.clear_den
#audit_ours OwnAbc.E1a.proj_SP
#audit_ours OwnAbc.E1a.transport
#audit_ours OwnAbc.E1a.e1a_own
#audit_ours OwnAbc.Step3.e2_own
#audit_ours Arithmetic.WittCoordinateVanishing.hGGHspan
#audit_ours Arithmetic.WittCoordinateVanishing.wittVectorSupport
#audit_ours AbsoluteShtuka.Proof.criterionBudget_of_coprime
#audit_ours AbsoluteShtuka.Proof.coprimeBudget_of_ruleBudget
#audit_ours AbsoluteShtuka.Proof.ruleBudget_of_goodPrimes
#audit_ours AbsoluteShtuka.Proof.digitModelPinch
#audit_ours AbsoluteShtuka.Proof.arakelovDegree_exists
#audit_ours AbsoluteShtuka.Proof.degree_bound
#audit_ours AbsoluteShtuka.Proof.liftFamily
#audit_ours AbsoluteShtuka.Proof.rootPrimeData_of_lifts
#audit_ours AbsoluteShtuka.Proof.scaleChoice
#audit_ours AbsoluteShtuka.Proof.goodPrimeSelection_of_geometry
#audit_ours AbsoluteShtuka.Proof.criterionBudget_of_geometry
#audit_ours OwnAbc.criterionBudget_of_datum
#audit_ours AbsoluteShtuka.Chain.step8_dualNumber
#audit_ours AbsoluteShtuka.Chain.step10_flat_of_lowerBound
#audit_ours AbsoluteShtuka.Chain.step11_existence_of_flat
#audit_ours AbsoluteShtuka.Chain.existence
#audit_ours OwnAbc.abc_of_datum
#audit_ours OwnAbc.abc
#audit_ours OwnAbc.Step10.diag_split
#audit_ours OwnAbc.Step10.diag_split_weak
