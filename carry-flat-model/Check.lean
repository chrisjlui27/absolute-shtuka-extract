import CarryFlatModel
open CarryFlatModel
-- Theorem 1: every base b ≥ 3, every depth n
#check @carryMatrix_posDef
#print axioms carryMatrix_posDef
#print axioms carry_F_pos
-- Theorem 2: base 2, n ≥ 3
#check @base_two_eigenvalues
#print axioms base_two_eigenvalues
#print axioms base_two_inertia
#print axioms base_two_negative
#print axioms base_two_pos_on_hyperplane
-- abstract layer
#print axioms primal_dual
#print axioms P_pivot
#print axioms F_pos
#print axioms F_pos_on_hyperplane
#print axioms inertia_of_hyperplane
-- tau facts
#print axioms tau_mono
#print axioms tau_le_half
#print axioms tau_2_3
-- single carry mod 8 in a zero-curvature model
#check @hilbert_carry_pair_not_flat
#print axioms hilbert_carry_pair_not_flat
