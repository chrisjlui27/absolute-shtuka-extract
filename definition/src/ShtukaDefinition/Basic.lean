import New.Model.Adelic.Main

/-!
# A non-constructive candidate for the Definition: Schmidt data plus a Gaussian layer

This file states a candidate for the withheld "Definition" behind Alpöge's abc proof, in the language
of Luke Sernau's refactor `lsernau/abc-lean` (commit `6b1a33c`), and proves in Lean that it yields
an adelic model, the refactor's form of the arithmetic Gaussian geometry.

**The datum (`SchmidtDatum K`).** Over a number field `K`:
* a convex log volume `J` of labelled matrices over `K` (the global log volume; for Schmidt's
  classical picture `J v β = max_I ∑_{i ∈ I} βᵢ` over column bases `I`), homogeneous, with
  Chernoff's upper tail bound;
* for each prime `𝔭`, a convex log volume `Δ 𝔭` over the algebraic integers that sees the order at
  `𝔭` (`hasOrderGE`; classically `Δ 𝔭 v β = max_I (∑ βᵢ - ord_𝔭 det v_I)`);
* Hadamard's bound with no error: on integral matrices that are surjective over `𝓞 K`, the weighted
  losses `∑ w_𝔭 (J - Δ 𝔭)` lie between `0` and `∑ⱼ log (mass of row j)`.

These are all the fields of Sernau's `LocalLogVolumeFamily K` except one.

**The Gaussian layer (`SchmidtDatum.GaussianLayer`).** The one remaining field, Sernau's
`le_pairLogVolume_sub`: for a profile of variance `12`, the pair log volume
`M r = J ((1 1); (x, 1), (0, r))`, which plays `E max (X + 1, r)`, drops by at least `exp (-5)`
between `r = 0` and `r = -5`. It says that the variable `X` named by the profile is not zero.

**Results.**
* `localLogVolumeFamilyEquiv`: a datum together with a Gaussian layer is exactly a
  `LocalLogVolumeFamily K`. Nothing is added or dropped.
* `nonempty_adelicModel` (**the Definition gives the geometry**): a datum with a Gaussian layer
  gives an `AdelicModel K`. The proof is Sernau's step 4 (`AdelicModel.nonempty`) with the existence
  theorem of step 3 replaced by the datum. It uses Hahn–Banach/Markov–Kakutani for the height, but
  no part of steps 1–3 (no seed, no geodesic functional, no invariant mean over rank families).
* `exists_gaussianLayer`: the Definition is not vacuous. Sernau's steps 1–3 produce such a datum
  over every number field (non-constructively).
* In `ShtukaDefinition.ProfileBlind`: every datum whose global log volume ignores the profiles of the
  labels, in particular Schmidt's classical datum, fails the Gaussian layer. So the layer is
  exactly the demand that `J` see the Gaussian variables.

The normalisation `‖F(fair coin)‖² = log 2` of the Gaussian model is not a field of the datum: the
model rescales the coefficients by `normalizingFactor`, which the Gaussian layer makes positive.
-/

open NumberField IsDedekindDomain Discrete ValuedModule Tensor Gaussian
open scoped NNReal

noncomputable section

namespace ShtukaDefinition

variable (K : Type) [Field K] [NumberField K]

/-- **Schmidt data over `K`.** A global convex log volume `J` over `K` (homogeneous, with Chernoff's
upper tail), local convex log volumes `Δ 𝔭` over the algebraic integers that see the order at `𝔭`,
and Hadamard's bound for the weighted losses with no error. All fields of Sernau's
`LocalLogVolumeFamily K` but the non-degeneracy `le_pairLogVolume_sub`, which is
`SchmidtDatum.GaussianLayer`. Classical example (not formalised here): `J v β = max_I ∑_{i ∈ I} βᵢ`
and `Δ 𝔭 v β = max_I (∑_{i ∈ I} βᵢ - ord_𝔭 det v_I)`, over sets `I` of columns with
`det v_I ≠ 0`, ignoring the profiles; Hadamard's bound is then Hadamard's inequality and the product
formula (the extract's `explicit-cone/ExplicitCone/TropicalLogVolume.lean` proves it over `ℤ`). -/
structure SchmidtDatum where
  /-- The global log volume over `K`. -/
  J : ConvexLogVolume K
  /-- Homogeneity, as in `GaussianLogVolume.homogeneous`. -/
  homogeneous : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ K}, v.mulVec.Surjective →
    ∀ c > (0 : ℝ≥0), ∀ p, J.vol v (c • p) = c * J.vol v p
  /-- Chernoff's upper tail, as in `GaussianLogVolume.pairLogVolume_zero_le`. -/
  pairLogVolume_zero_le : ∀ g a, J.toLogVolume.pairLogVolume (frame g a) 0 ≤ laplace a
  /-- The local log volume at a prime. -/
  Δ (𝔭 : HeightOneSpectrum (𝓞 K)) : ConvexLogVolume (𝓞 (AlgebraicClosure K))
  /-- `Δ 𝔭` sees the order at `𝔭`, as in `LocalLogVolumeFamily.hasOrderGE`. -/
  hasOrderGE : ∀ 𝔭 (e : ℕ), ∀ a ∈ 𝔭.asIdeal ^ e, (Δ 𝔭).HasOrderGE (algebraMap _ _ a) e
  /-- Hadamard's bound with no error, as in `LocalLogVolumeFamily.sum_loss_mem_Icc`. -/
  sum_loss_mem_Icc : ∀ (P : Finset _) {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ (𝓞 K)},
    v.mulVec.Surjective → ∀ p,
    ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm * (J.vol (v.mapAlgebraMap K) p - (Δ 𝔭).vol (v.mapAlgebraMap _) p) ∈
      Set.Icc 0 (∑ j, Real.log (mass (v j)))

namespace SchmidtDatum

variable {K}

/-- **The Gaussian layer.** The variable named by a profile of variance `12` is not zero: the pair
log volume `M r`, which plays `E max (X + 1, r)`, drops by at least `exp (-5)` from `r = 0` to
`r = -5`. This is Sernau's `GaussianLogVolume.le_pairLogVolume_sub`, the one field of
`LocalLogVolumeFamily` that the classical datum fails. -/
def GaussianLayer (D : SchmidtDatum K) : Prop :=
  ∀ g ξ, siteVariance ξ = 12 →
    letI M := D.J.toLogVolume.pairLogVolume (frame g (ξ, 1))
    Real.exp (-5) ≤ M 0 - M (-5)

/-- A datum with a Gaussian layer is a family of local log volumes. -/
def toLocalLogVolumeFamily (D : SchmidtDatum K) (layer : D.GaussianLayer) :
    LocalLogVolumeFamily K where
  toConvexLogVolume := D.J
  homogeneous := D.homogeneous
  pairLogVolume_zero_le := D.pairLogVolume_zero_le
  le_pairLogVolume_sub := layer
  Δ := D.Δ
  hasOrderGE := D.hasOrderGE
  sum_loss_mem_Icc := D.sum_loss_mem_Icc

/-- The datum of a family of local log volumes: forget the non-degeneracy. -/
def ofLocalLogVolumeFamily (h : LocalLogVolumeFamily K) : SchmidtDatum K where
  J := h.toConvexLogVolume
  homogeneous := h.homogeneous
  pairLogVolume_zero_le := h.pairLogVolume_zero_le
  Δ := h.Δ
  hasOrderGE := h.hasOrderGE
  sum_loss_mem_Icc := h.sum_loss_mem_Icc

theorem gaussianLayer_ofLocalLogVolumeFamily (h : LocalLogVolumeFamily K) :
    (ofLocalLogVolumeFamily h).GaussianLayer :=
  h.le_pairLogVolume_sub

variable (K) in
/-- **Nothing is added or dropped**: data with a Gaussian layer are exactly Sernau's families of
local log volumes. -/
def localLogVolumeFamilyEquiv :
    {D : SchmidtDatum K // D.GaussianLayer} ≃ LocalLogVolumeFamily K where
  toFun D := D.1.toLocalLogVolumeFamily D.2
  invFun h := ⟨ofLocalLogVolumeFamily h, gaussianLayer_ofLocalLogVolumeFamily h⟩
  left_inv _ := rfl
  right_inv _ := rfl

end SchmidtDatum

/-- **An adelic model from a family of local log volumes.** This is the body of Sernau's
`AdelicModel.nonempty` with the family as a hypothesis instead of the existence theorem
`LocalLogVolumeFamily.nonempty`: the model of `J`, the lattices of the `Δ 𝔭`, and a height from
Hadamard's bound by a theorem of Hahn–Banach type. -/
theorem nonempty_adelicModel_of_localLogVolumeFamily (h : LocalLogVolumeFamily K) :
    Nonempty (AdelicModel K) := by
  let G := h.model
  let c := h.normalizingFactor
  let L : GlobalLattices G := h.localLattices
  obtain ⟨η, price, additive, invariant⟩ := L.exists_invariant_height h.hadamardBound
  have steps (𝔭 ζ a) : (L 𝔭).lattice ((G.filtration (.ofCoeffs ζ)).step a) =
      (h.Δ 𝔭).stepLattice (Gaussian.frame 1 (c • ζ, -a)) := by
    simpa [Gaussian.frame, PartitionProfile.ofCoeffs_smul] using!
      congrArg (·.1) (h.localLattices_step 𝔭 (c • .ofCoeffs ζ, -a))
  exact ⟨{
    toGaussianModel := G
    dense := h.dense_isDefinableFrom
    dist_truncate_sq_le x := h.dist_truncate_sq_le (c • x)
    lattices := L
    lattice_step_mem_uIcc 𝔭 ξ ζ a b := by
      simp only [steps, smul_add, neg_add]
      exact (h.Δ 𝔭).stepLattice_add_mem_uIcc 1 (c • ξ, -a) (c • ζ, -b) 1
    η
    η_add := additive
    η_infKer_add_le A _ _ p s n := by linarith [price _ _ _ (.infKer p s n)]
    η_smul := invariant }⟩

/-- **The Definition gives the geometry.** Schmidt data with a Gaussian layer give an adelic model
of `K`: a Gaussian model generated by its steps, with thin tails, equivariant lattices at all primes
keeping the filtrations additive modulo `π`, and an additive, invariant height obeying the
Liouville-type rise bound. The normalisation `‖F(fair coin)‖² = log 2` comes with it. -/
theorem nonempty_adelicModel (D : SchmidtDatum K) (layer : D.GaussianLayer) :
    Nonempty (AdelicModel K) :=
  nonempty_adelicModel_of_localLogVolumeFamily K (D.toLocalLogVolumeFamily layer)

/-- **The Definition is not vacuous.** Over every number field some Schmidt datum has a Gaussian
layer. This is Sernau's existence theorem of step 3 (seed, geodesic functional, invariant mean over
rank families), which is non-constructive. -/
theorem exists_gaussianLayer : ∃ D : SchmidtDatum K, D.GaussianLayer :=
  let ⟨h⟩ := LocalLogVolumeFamily.nonempty K
  ⟨SchmidtDatum.ofLocalLogVolumeFamily h, SchmidtDatum.gaussianLayer_ofLocalLogVolumeFamily h⟩

end ShtukaDefinition
