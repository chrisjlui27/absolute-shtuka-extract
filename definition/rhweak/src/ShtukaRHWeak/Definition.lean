import New.Model.Adelic.Main

/-!
# The working Definition without the layer scale and without thin tails (RH-weak fork)

This file lives in a fork of Sernau's tree (`lsernau/abc-lean` @ `6b1a33c`) with three changes
(see `rhweak/README.md`): `AdelicModel` has no thin-tail field `dist_truncate_sq_le`;
`GaussianLogVolume` has a constant `layerConstant > 0` in place of the numeral `exp (-5)`; and the
variance bound reads `c · Var ≤ 60 ‖F‖²`. In this fork the working Definition needs only two of
abc's three extra hypotheses, `Homogeneous` and `ChernoffTail`: the layer constant may be any
`c > 0` (`LayerScale` is dropped). The structure is copied verbatim from
`definition/working/WorkingDefinition/Basic.lean`.
-/

open NumberField IsDedekindDomain Discrete ValuedModule Tensor Gaussian
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace WorkingDefinition

/-- **The working Definition, clauses 1 and 2, over a number field `K`.** -/
structure _root_.WorkingDefinition (K : Type) [Field K] [NumberField K] where
  -- Clause 1: the rigid height datum.
  /-- The global log volume, with the three rules of a log volume (monotone under maps that respect
  the labels, superadditive on block triangular matrices, additive on block diagonal ones). -/
  height : LogVolume K Label
  /-- Rigidity: on the identity matrix the value is Schmidt's, the sum of the shifts. -/
  one : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → Label),
    height.vol (1 : Matrix ι ι K) p = ∑ i, (p i).2
  /-- Convexity in the labels (with `one` and the rules, L-convexity). -/
  convexOn : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ K}, v.mulVec.Surjective →
    ∀ g : κ → LocalPerm, ConvexOn ℝ .univ (height.vol v <| frames g ·)
  /-- The places: one local log volume per prime. -/
  Δ (𝔭 : HeightOneSpectrum (𝓞 K)) : ConvexLogVolume (𝓞 (AlgebraicClosure K))
  /-- Each place sees the order at its prime (the pole order of the radical clause, read on the
  datum). -/
  hasOrderGE : ∀ 𝔭 (e : ℕ), ∀ a ∈ 𝔭.asIdeal ^ e, (Δ 𝔭).HasOrderGE (algebraMap _ _ a) e
  /-- The places are one global functional re-priced per prime: the product formula, as Hadamard's
  bound with no error. -/
  sum_loss_mem_Icc : ∀ (P : Finset _) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ (𝓞 K)}, v.mulVec.Surjective → ∀ p,
    ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm *
      (height.vol (v.mapAlgebraMap K) p - (Δ 𝔭).vol (v.mapAlgebraMap _) p) ∈
      Set.Icc 0 (∑ j, Real.log (mass (v j)))
  -- Clause 2: the information layer with one constant `c > 0`.
  /-- The layer is a law of Gaussian variables: invariant under the symmetries of profiles (local
  permutations of the sample space and rotations `X ↦ a X + b X'`). -/
  invariant : ∀ (g : PartitionProfile.Symmetry) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ K}, v.mulVec.Surjective → ∀ p, height.vol v (g • p) = height.vol v p
  /-- The one constant of the layer. -/
  layerConstant : ℝ
  layerConstant_pos : 0 < layerConstant
  /-- The layer is not zero, uniformly: at variance `12` the variable falls below `-1` with a
  probability that `layerConstant` bounds below. -/
  layer : ∀ g ξ, siteVariance ξ = 12 →
    letI M := height.pairLogVolume (frame g (ξ, 1))
    layerConstant ≤ M 0 - M (-5)

variable {K : Type} [Field K] [NumberField K] (W : WorkingDefinition K)

/-- The global log volume of clause 1 as Sernau's `ConvexLogVolume`. -/
def J : ConvexLogVolume K where
  toLogVolume := W.height
  one := W.one
  invariant := W.invariant
  convexOn := W.convexOn

/-- Homogeneity of the global log volume (the symmetry `π ↦ π ^ c`). -/
def Homogeneous : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ K}, v.mulVec.Surjective →
    ∀ c > (0 : ℝ≥0), ∀ p, W.height.vol v (c • p) = c * W.height.vol v p

/-- Chernoff's upper tail for the layer: `E max (X + β, 0) ≤ exp (β + Q / 2)`. -/
def ChernoffTail : Prop :=
  ∀ g a, W.height.pairLogVolume (frame g a) 0 ≤ laplace a

/-- **No layer scale**: with homogeneity and the Chernoff tail, a working Definition with *any*
layer constant `c > 0` is a family of local log volumes of the fork. -/
def toLocalLogVolumeFamily (hom : W.Homogeneous) (tail : W.ChernoffTail) :
    LocalLogVolumeFamily K where
  toConvexLogVolume := W.J
  homogeneous := hom
  pairLogVolume_zero_le := tail
  layerConstant := W.layerConstant
  layerConstant_pos := W.layerConstant_pos
  le_pairLogVolume_sub := W.layer
  Δ := W.Δ
  hasOrderGE := W.hasOrderGE
  sum_loss_mem_Icc := W.sum_loss_mem_Icc

end WorkingDefinition

namespace ShtukaRHWeak

variable (K : Type) [Field K] [NumberField K]

/-- An adelic model of the fork (no thin tails) from a family of local log volumes with any layer
constant: Sernau's step 4 with the family as hypothesis, as in `ShtukaDefinition.Basic`, without the
line for `dist_truncate_sq_le`. -/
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
    lattices := L
    lattice_step_mem_uIcc 𝔭 ξ ζ a b := by
      simp only [steps, smul_add, neg_add]
      exact (h.Δ 𝔭).stepLattice_add_mem_uIcc 1 (c • ξ, -a) (c • ζ, -b) 1
    η
    η_add := additive
    η_infKer_add_le A _ _ p s n := by linarith [price _ _ _ (.infKer p s n)]
    η_smul := invariant }⟩

/-- The hypothesis of the threaded RH proof in the fork: a working Definition over `K` with
homogeneity and the Chernoff tail, and any layer constant. -/
class HasDefinitionAt : Prop where
  out : ∃ W : WorkingDefinition K, W.Homogeneous ∧ W.ChernoffTail

theorem HasDefinitionAt.nonempty_adelicModel [h : HasDefinitionAt K] : Nonempty (AdelicModel K) :=
  let ⟨W, hom, tail⟩ := h.out
  nonempty_adelicModel_of_localLogVolumeFamily K (W.toLocalLogVolumeFamily hom tail)

end ShtukaRHWeak
