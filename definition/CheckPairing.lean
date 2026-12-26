import PairingBound
import PairingBound.Slack
import PairingBound.Tensor
import PairingBound.Coding
import PairingBound.InfoTheory.CodingLemma
import PairingBound.PrimeLegs
import PairingBound.CarryTriangle
import PairingBound.MuxReduction
import PairingBound.MuxIdentities
import PairingBound.MuxFlat
import PairingBound.UnionAngle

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
-- Theorem B: the pairing is at most the mutual information (Dec 25, complete).
#check @ModP.pairing_powMap
#check @ModP.pairing_le_of_codingAt
#check @ModP.pairing_le_mutualInfo
#check @PairingBound.expect_sum_abs_sub_le
#check @PairingBound.condEntropy_le_prob_ne_mul_log_add
#check @PairingBound.exists_balanced_card_ne_le
#check @PairingBound.prob_typical_le
#check @PairingBound.exists_colouring
#check @PairingBound.exists_coupling
#check @ModP.codingLemma
#check @ModP.inner_info_le_mutualInfo'

#print axioms ModP.entropy_mul_sub_sqrt_le
#print axioms ModP.inner_info_add_entropy_le
#print axioms ModP.inner_info_eq_iff_splits
#print axioms ModP.exists_remainder
#print axioms ModP.remainder_unique
#print axioms ModP.inner_info_add_inner_info_le
#print axioms ModP.entropy_sub_sqrt_le_inner_info
#print axioms ModP.inner_info_add_entropy_le_add_sqrt
#print axioms ModP.dist_info_le_sqrt_add_sqrt
#print axioms ModP.pairing_powMap
#print axioms ModP.pairing_le_of_codingAt
#print axioms ModP.pairing_le_mutualInfo
#print axioms PairingBound.expect_sum_abs_sub_le
#print axioms PairingBound.condEntropy_le_prob_ne_mul_log_add
#print axioms PairingBound.exists_balanced_card_ne_le
#print axioms PairingBound.prob_typical_le
#print axioms PairingBound.exists_colouring
#print axioms PairingBound.exists_coupling
#print axioms ModP.codingLemma
#print axioms ModP.inner_info_le_mutualInfo'
-- Prime legs are orthogonal (Dec 25): zero mutual information ⇒ zero pairing; CRT instance.
#check @ModP.inner_info_eq_zero_of_mutualInfo_eq_zero
#check @ModP.norm_info_pair_sq_of_mutualInfo_eq_zero
#check @ModP.entropy_uniform_eq
#check @ModP.entropy_crt_legs
#check @ModP.inner_info_crt_legs
#print axioms ModP.inner_info_crt_legs
#print axioms ModP.norm_info_pair_sq_of_mutualInfo_eq_zero
#check @ModP.entropy_pair_eq_of_injective
#check @ModP.addition_triple_synergy
#print axioms ModP.addition_triple_synergy

-- The carry triangle (Dec 25): no flat entropy cone, band, bottom criterion, curvature at the carry.
#check @CarryTriangle.not_cancel
#check @CarryTriangle.no_flat_embedding
#check @CarryTriangle.carry_pairing_bounds
#check @CarryTriangle.carry_bottom_iff
#check @CarryTriangle.carry_curvature
#print axioms CarryTriangle.not_cancel
#print axioms CarryTriangle.no_flat_embedding
#print axioms CarryTriangle.carry_pairing_bounds
#print axioms CarryTriangle.carry_bottom_iff
#print axioms CarryTriangle.carry_curvature
-- MUX reduction of the carry pairing (Dec 25): 2q ≤ s ≤ 2 log 2 − 2q.
#print axioms MuxReduction.mux_squeeze
#print axioms MuxReduction.carry_flat_of_mux_flat
#print axioms MuxReduction.mux_le_of_bottom
-- MUX identities (Dec 25): the hypotheses of the MUX squeeze proved; the squeeze is unconditional.
#check @MuxIdentities.pairing_eq_of_perm
#check @MuxIdentities.infoComp_pair_of_balanced
#check @MuxIdentities.frame_sum
#check @MuxIdentities.mux_squeeze
#check @MuxIdentities.carry_flat_of_mux_flat
#check @MuxIdentities.q_le_of_bottom
#check @MuxIdentities.q_le_half
#check @MuxIdentities.log_two_add_q_le_tee
#check @MuxIdentities.s_add_two_mul_tee_le
#print axioms MuxIdentities.frame_sum
#print axioms MuxIdentities.mux_squeeze
#print axioms MuxIdentities.carry_flat_of_mux_flat
#print axioms MuxIdentities.q_le_of_bottom
#print axioms MuxIdentities.q_le_half
-- MUX flat reading (Dec 25, second thread): q + t ≤ 2 log 2 by superadditivity; q = ½ log 2 ⟺ split ∧ t = log 2 + q.
#check @MuxIdentities.q_add_tee_le
#check @MuxIdentities.q_add_tee_eq_iff_splits
#check @MuxIdentities.q_le_half_of_superadditive
#check @MuxIdentities.q_eq_half_iff
#print axioms MuxIdentities.mux_vsel_split
#print axioms MuxIdentities.pairing_sel_vsel
#print axioms MuxIdentities.q_add_tee_le
#print axioms MuxIdentities.q_add_tee_eq_iff_splits
#print axioms MuxIdentities.q_le_half_of_superadditive
#print axioms MuxIdentities.q_eq_half_iff
#print axioms MuxIdentities.tee_of_q_eq_half
-- Union angle is a metric (Dec 26): angle paths through any auxiliary variables never beat Theorem A.
#check @PairingBound.UnionAngle.unionAngle_triangle
#print axioms PairingBound.UnionAngle.key
#print axioms PairingBound.UnionAngle.unionAngle_triangle
#print axioms PairingBound.UnionAngle.unionAngle_nested
