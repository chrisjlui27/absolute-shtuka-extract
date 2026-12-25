import DefinitionAnchors

/-! Axiom report for the Lean anchors of the reworded Definition (Dec 25 2026). -/

open DefinitionAnchors

-- Clause 2: the information layer has one constant.
#check @InformationLayer.rescale
#check @InformationLayer.norm_info_sq
#check @InformationLayer.norm_info_sq_eq
#check @not_cancellative
#check @InformationLayer.bit_eq_zero_of_cancellative
#check @InformationLayer.constant_eq_zero_of_cancellative
#check @InformationLayer.exists_dist_sq_eq

#print axioms InformationLayer.norm_info_sq
#print axioms InformationLayer.norm_info_sq_eq
#print axioms not_cancellative
#print axioms InformationLayer.bit_eq_zero_of_cancellative
#print axioms InformationLayer.constant_eq_zero_of_cancellative
#print axioms InformationLayer.exists_dist_sq_eq

-- Clause 1: the height datum is rigid on one profile.
#check @sum_le_vol_of_basis
#check @vol_eq_sum_of_respects
#check @isGreatest_vol
#check @Gaussian.ConvexLogVolume.isGreatest_vol_of_profile
#check @Gaussian.ConvexLogVolume.sum_le_vol
#check @Gaussian.ConvexLogVolume.vol_eq_of_profile

#print axioms sum_le_vol_of_basis
#print axioms isGreatest_vol
#print axioms Gaussian.ConvexLogVolume.isGreatest_vol_of_profile
#print axioms Gaussian.ConvexLogVolume.sum_le_vol
#print axioms Gaussian.ConvexLogVolume.vol_eq_of_profile

-- Common core of the two height data: the map from Sernau's `LocalLogVolumeFamily`.
#check @DefinitionCore.HeightCore
#check @DefinitionAnchors.CoreOfSernau.columnRules
#check @DefinitionAnchors.CoreOfSernau.convexOn_shifts
#check @DefinitionAnchors.CoreOfSernau.heightCore

#print axioms DefinitionCore.HeightCore.loss_fromBlocks
#print axioms DefinitionAnchors.CoreOfSernau.columnRules
#print axioms DefinitionAnchors.CoreOfSernau.convexOn_shifts
#print axioms DefinitionAnchors.CoreOfSernau.heightCore
