import P.Framework.GaussianModels.StepRankIntegrals.ArithmeticGaussianGeometry

/-!
# The "shtuka" object of Alpöge's release, on its own

The word "shtuka" does not occur in the release. The object that plays the role is
`ArithmeticProofFramework.ArithmeticGaussianGeometry`: a mass-one system of ℚ-submodules with a
real-valued rank (`GaussianGeometry ℚ`, 13 fields), one place `pl ℓ` per prime with a scale flow
(`map_smul_eq_scale_padicValInt`), the product inequality `primeDefectBound`, and a rank-preserving
reduction `red P` to a residue geometry over `AlgebraicClosure (ZMod P)` (21 own fields).

This module imports only the definition (and what it needs); nothing about abc and nothing about
existence.
-/

namespace AbsoluteShtuka

/-- Alias, so the object has a name of its own in this project. -/
abbrev Shtuka := ArithmeticProofFramework.ArithmeticGaussianGeometry

end AbsoluteShtuka
