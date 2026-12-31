# Step 11: release closures by sub-step (Dec 31)

Measured with `#audit_ours` against `AbsoluteShtuka.Chain.S11Existence` (release built, 11,416 jobs).
"Release theorems" = repository theorems in the closure. The stages overlap heavily, so the numbers don't add up to the total.

| Sub-step | Release theorem | Release theorems |
|---|---|---|
| 11a, flat ⇒ binary Gaussian model | `step11_binaryModel` | 4,550 |
| · rank as far-field slope + Gaussian law (`FlatMassMoveMoveData`) | `FlatRealization.moveHcolsMatrix` | 3,333 |
| · prime functionals Δ_ℓ | `FlatRealization.exists_primeFunctionals_of_flat_realization` | 2,172 |
| · star, case all U_ℓ = 0 | `IntegralFlatTheory.logLeH` | 3 |
| 11b, binary model ⇒ geometry | `step11_geometry_of_binaryModel` | 3,728 |
| · binary ⇒ mixed-alphabet seed | `GaussianSeedModel.nonempty_mixedAlphabetSeed_of_binary` | 1,147 |
| · seed ⇒ represented model | `GaussianSeedModel.nonempty_representedGaussianModel_of_seed` | 2,809 |
| · represented ⇒ power-invariant | `RepresentedGaussianModel.nonempty_powerInvariantGaussianModel` | 2,505 |
| · power-invariant ⇒ geometry (34 fields) | `PowerInvariantGaussianModel.nonempty_arithmeticGaussianGeometry_of_powerInvariantModel` | 2,825 |

The smallest real stage is binary ⇒ mixed-alphabet seed (1,147). `logLeH` is a 3-theorem lemma (the product
formula for one integer); owning it alone moves no stage.
