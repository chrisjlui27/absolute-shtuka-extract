import AbsoluteShtuka.Chain.S10Flat
import AbsoluteShtuka.Chain.S07PrimeSelection
import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.ExistsPrimeFunctionalsOfFlatRealization
import P.Framework.GaussianModels.StepRankIntegrals.SurjectiveIffValuation

/-!
# Step 11. From a flat to the geometry

*Human proof §8.* Evaluate the flat on planar tensor families with a far leg and regularise over type classes
(rank with Gaussian noise); take `ℓ`-adic soft-minimum prices of the flat (prime functionals `Δ_ℓ`, which reduce to
`v_ℓ` on scalars and satisfy a column product formula); change alphabet, take ultralimits, make the model
power-invariant; then fill the geometry's fields. No new inequality is proved after the flat.

Release chain: `nonempty_binaryGaussianModel_of_liouvilleFlat` (flat ⇒ binary Gaussian model) and
`nonempty_arithmeticGaussianGeometry_of_binaryModel` (seed ⇒ represented model ⇒ power-invariant model ⇒ geometry).
-/

namespace AbsoluteShtuka.Chain
open ArithmeticProofFramework

/-- **Step 11a.** A flat certificate gives a binary Gaussian model. -/
theorem step11_binaryModel (C : FlatCertificate) : Nonempty BinaryGaussianModel :=
  FlatRealization.nonempty_binaryGaussianModel_of_liouvilleFlat C

/-- **Step 11b.** A binary Gaussian model gives a geometry. -/
theorem step11_geometry_of_binaryModel (m : BinaryGaussianModel) : Existence :=
  nonempty_arithmeticGaussianGeometry_of_binaryModel m

/-- **Step 11.** A flat certificate gives a geometry. -/
theorem step11_existence_of_flat (C : Nonempty FlatCertificate) : Existence :=
  let ⟨c⟩ := C
  let ⟨m⟩ := step11_binaryModel c
  step11_geometry_of_binaryModel m

end AbsoluteShtuka.Chain
