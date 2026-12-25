# LayerFamily: Sernau's family calculus without the unit of length

Copies of `src/New/ModP/Family/{EntropyCone, Info, OppositeInfo, Basic, Order, SubtractInfo, Lattice}.lean`
and the first section of `Entropy.lean` from `lsernau/abc-lean` @ `6b1a33c` (Apache License 2.0).

Changes: namespace `ModP` → `ModPLayer`; the field `norm_point_sq` (`‖F(bit)‖² = log 2`) deleted from the
class `EntropyCone`; 25 lemmas in Sernau's `Discrete.Independent`, `Discrete.Uniform` and
`ModP.DependsOnVar` namespaces renamed with a suffix `L` so the copy can be imported next to the
original. Every other proof is unchanged and compiles without the deleted field. In `Entropy.lean`,
`norm_one_sq` is replaced by `norm_one_sq_mul_log_two` (`‖𝓘(E)‖² · log 2 = ‖F(bit)‖² · log N`), and
`infoComp_eq_zero_of_bit`, `info_eq_zero_of_bit` are new. Used by `../LayerRigidityZero.lean`.
