import PairingBound
import PairingBound.Slack

/-! Axiom report for the pairing bounds. -/

#check @ModP.entropy_mul_sub_sqrt_le
#check @ModP.inner_info_add_entropy_le
#check @ModP.inner_info_eq_iff_splits
#check @ModP.exists_remainder
#check @ModP.remainder_unique
#check @ModP.inner_info_add_inner_info_le
#check @ModP.entropy_sub_sqrt_le_inner_info
#check @ModP.inner_info_add_entropy_le_add_sqrt
#check @ModP.dist_info_le_sqrt_add_sqrt

#print axioms ModP.entropy_mul_sub_sqrt_le
#print axioms ModP.inner_info_add_entropy_le
#print axioms ModP.inner_info_eq_iff_splits
#print axioms ModP.exists_remainder
#print axioms ModP.remainder_unique
#print axioms ModP.inner_info_add_inner_info_le
#print axioms ModP.entropy_sub_sqrt_le_inner_info
#print axioms ModP.inner_info_add_entropy_le_add_sqrt
#print axioms ModP.dist_info_le_sqrt_add_sqrt
