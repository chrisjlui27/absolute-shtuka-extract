import ExplicitCone

open ExplicitCone

-- Atomic laws: rotations force every atom to 0.
#check @atoms_eq_zero
#check @atoms_eq_zero_of_finite
#check @atomic_rotation_stable_law_eq_dirac_zero
#check @atomic_law_of_all_rotations
#check @coin_not_rotation_stable
#check @second_moment_eq_zero
-- Tropical log volumes: explicit solution of Hadamard's bound.
#check @tropΔ_le_tropJ
#check @sum_padicValInt_mul_log_le
#check @tropical_product_formula
#check @averaged_product_formula

#print axioms atoms_eq_zero
#print axioms atoms_eq_zero_of_finite
#print axioms atomic_rotation_stable_law_eq_dirac_zero
#print axioms atomic_law_of_all_rotations
#print axioms coin_not_rotation_stable
#print axioms second_moment_eq_zero
#print axioms diracCoupling
#print axioms tropΔ_le_tropJ
#print axioms sum_padicValInt_mul_log_le
#print axioms tropical_product_formula
#print axioms averaged_product_formula
