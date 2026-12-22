# explicit-cone: what of the cone X can be made explicit

Standalone Lean package (Lean 4.34.1, Mathlib d13f23b only). It does not import the root extract.

The cone X of limit filtrations (Sernau's `AdelicModel K`, mirefek's extract: 15 fields) "is not constructed
explicitly: it exists by a diagonal argument on planar tensor networks, duality and ultralimits" (Sernau's README;
Rubinstein's Dec 19 paper lists making it explicit as open). This package proves two pieces of the analysis in
`research/explicit-cone/explicit-cone-memo.md` (project files).

| Module | Theorem | Statement |
|---|---|---|
| `AtomicLaw` | `atoms_eq_zero` | countable atoms `S`, uncountably many rotations, every atom has a partner atom with `c·a + t·b ∈ S` ⇒ `S ⊆ {0}` |
| | `atoms_eq_zero_of_finite` | the same for finite `S` with infinitely many rotations |
| | `atomic_rotation_stable_law_eq_dirac_zero`, `atomic_law_of_all_rotations` | the same from couplings (`AtomicCoupling`: nonnegative weights, rows of atoms have mass, only atom pairs charged, rotated law on the atoms) |
| | `coin_not_rotation_stable`, `diracCoupling`, `second_moment_eq_zero` | a fair coin fails; the point mass at 0 passes; all atoms at 0 means second moment 0 |
| `TropicalLogVolume` | `tropΔ_le_tropJ` | `Δ_p ≤ J` |
| | `sum_padicValInt_mul_log_le` | `Σ_{p∈P} ord_p n · log p ≤ log |n|` for `n ≠ 0` |
| | `tropical_product_formula` | `0 ≤ Σ_{p∈P} log p (J − Δ_p) ≤ log |det v_f|` for a basis `f` attaining `J` |
| | `averaged_product_formula` | the same for `E J`, `E Δ_p` over any finite family of labels, bounded by `max_f log |det v_f|` |

Not formalized (plain math in the memo): the reduction from a Gaussian model to `AtomicCoupling` (rotations +
additivity + homogeneity + Birkhoff's two-chain lemma), and the classical Schmidt-height model that satisfies 14 of
the 15 `AdelicModel` fields.

All theorems use only `propext`, `Classical.choice`, `Quot.sound` (`check-output.txt`).

## Build

```
cd explicit-cone
lake build              # builds the needed part of Mathlib from source (~3,100 modules)
lake env lean Check.lean
```
