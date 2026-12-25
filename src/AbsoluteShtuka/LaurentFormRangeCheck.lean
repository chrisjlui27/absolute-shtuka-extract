import AbsoluteShtuka.LaurentFormRange

/-! Axiom report for `LaurentFormRange` (Dec 25 2026): the Gauss weight `exp (F / G)` is subadditive
exactly when `F.g y ≤ G` (for flats, `Vleft y ≤ G`, the release's range), at any number of legs, so the
Laurent form of the cheapest lift holds on the whole range. -/

open AbsoluteShtuka.LiftInfimum

#check @gaussSubadditive_of_g_le
#check @g_le_of_gaussSubadditive
#check @gaussSubadditive_iff
#check @sInf_mergedCostSet_eq_of_g_le
#check @Flat.gaussSubadditive_of_vleft_le
#check @Flat.gaussSubadditive_iff_vleft_le
#check @Flat.sInf_mergedCostSet_eq_of_vleft_le

#print axioms gaussSubadditive_of_g_le
#print axioms g_le_of_gaussSubadditive
#print axioms gaussSubadditive_iff
#print axioms sInf_mergedCostSet_eq_of_g_le
#print axioms Flat.gaussSubadditive_of_vleft_le
#print axioms Flat.gaussSubadditive_iff_vleft_le
#print axioms Flat.sInf_mergedCostSet_eq_of_vleft_le
