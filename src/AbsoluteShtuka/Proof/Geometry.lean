import AbsoluteShtuka.Definition

/-!
# §6 The geometry and its 21 axioms

Readable proof, §6 "The geometry and its 21 axioms" (the doc's H3 numbers them A1–A21 as Tau Ceti does).

`Geometry` is the release's `ArithmeticProofFramework.ArithmeticGaussianGeometry`, the object this project calls
the shtuka (`AbsoluteShtuka.Shtuka`). In four layers:

* **L1 subspaces with real dimension**: a mass-one system of `ℚ`-submodules with a real-valued rank
  (`GaussianGeometry ℚ`, 13 fields);
* **L2 Gaussian information noise**: exact central-limit behaviour for digit sums, used as smoothing for prime
  counting (bounded density, uncorrelated ⇒ independent, stability);
* **L3 places and the scale flow**: one place `pl ℓ` per prime with `map_smul_eq_scale_padicValInt`, and the
  product inequality `primeDefectBound`;
* **L4 reduction**: a rank-preserving reduction `red P` to a residue geometry over `F̄_P` (`AlgebraicClosure (ZMod P)`).

The geometry never sees a triple and never sees the radical. The abc proof uses it only through `Nonempty`
(§7), and existence is proved in the release, not here (§8).
-/

namespace AbsoluteShtuka.Proof

/-- **The geometry** (Alpöge's `ArithmeticGaussianGeometry`). -/
abbrev Geometry := ArithmeticProofFramework.ArithmeticGaussianGeometry

end AbsoluteShtuka.Proof
