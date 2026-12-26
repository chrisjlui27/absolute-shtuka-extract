import LayerConstant.Theorems.Abc

/-!
# abc from the working Definition with a bare layer constant `c > 0`

The working Definition (`WorkingDefinition.Basic`, Dec 25) words clause 2 as "one constant
`c > 0`". Its map onto Sernau's datum needed `LayerScale : exp (-5) ≤ c`, because Sernau's model
fixes the numeral `exp (-5)` and with it the truncation constant `2 ^ 17` (memo of PR 64: reasoned,
not compiled). Here that hypothesis is dropped. On the patched tree the model takes the constant as
a parameter: with `exp (-5) ≤ 2 ^ τ c` the truncation constant is `2 ^ (17 + τ)`, the scales and the
degree bound `Y` of the vanishing theorem must exceed `2 ^ τ`, and in slope one this is a Witt
depth `2 ^ l ≥ 2 ^ τ`. The cost is in the constant only: abc holds with
`log K = 2 ^ 2 ^ (12 max(n, τ) + 89)` for `ε = 1 / (n + 1)`.

`WorkingDefinition` is restated here (same fields as `WorkingDefinition.Basic`) because that file
imports `ShtukaDefinition.Basic`, which is written for the unpatched tree.

Main results:
* `abc_explicit_of_workingDefinition`: from a working Definition over `ℚ` with homogeneity and the
  Chernoff tail (no `LayerScale`), abc with the explicit constant above, for the `τ` read off `c`.
* `abc_of_workingDefinition`: the `ε` form of abc, from the same hypotheses.
* `abc_of_gaussianLayerWith`: the same from a Schmidt datum over `ℚ` with a layer of any constant
  `c > 0`.
-/

open NumberField IsDedekindDomain Discrete ValuedModule Tensor Gaussian
open UniqueFactorizationMonoid
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace LayerConstant

/-- **The working Definition, clauses 1 and 2, over a number field `K`** (as in
`WorkingDefinition.Basic`). -/
structure WorkingDefinition (K : Type) [Field K] [NumberField K] where
  /-- The global log volume, with the three rules of a log volume. -/
  height : LogVolume K Label
  /-- Rigidity: on the identity matrix the value is Schmidt's, the sum of the shifts. -/
  one : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → Label),
    height.vol (1 : Matrix ι ι K) p = ∑ i, (p i).2
  /-- Convexity in the labels. -/
  convexOn : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ K}, v.mulVec.Surjective →
    ∀ g : κ → LocalPerm, ConvexOn ℝ .univ (height.vol v <| frames g ·)
  /-- The places: one local log volume per prime. -/
  Δ (𝔭 : HeightOneSpectrum (𝓞 K)) : ConvexLogVolume (𝓞 (AlgebraicClosure K))
  /-- Each place sees the order at its prime. -/
  hasOrderGE : ∀ 𝔭 (e : ℕ), ∀ a ∈ 𝔭.asIdeal ^ e, (Δ 𝔭).HasOrderGE (algebraMap _ _ a) e
  /-- The product formula, as Hadamard's bound with no error. -/
  sum_loss_mem_Icc : ∀ (P : Finset _) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ (𝓞 K)}, v.mulVec.Surjective → ∀ p,
    ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm *
      (height.vol (v.mapAlgebraMap K) p - (Δ 𝔭).vol (v.mapAlgebraMap _) p) ∈
      Set.Icc 0 (∑ j, Real.log (mass (v j)))
  /-- The layer is invariant under the symmetries of profiles. -/
  invariant : ∀ (g : PartitionProfile.Symmetry) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ K}, v.mulVec.Surjective → ∀ p, height.vol v (g • p) = height.vol v p
  /-- The one constant of the layer. -/
  layerConstant : ℝ
  layerConstant_pos : 0 < layerConstant
  /-- The layer is not zero, uniformly, with constant `layerConstant`. -/
  layer : ∀ g ξ, siteVariance ξ = 12 →
    letI M := height.pairLogVolume (frame g (ξ, 1))
    layerConstant ≤ M 0 - M (-5)

namespace WorkingDefinition

variable {K : Type} [Field K] [NumberField K] (W : WorkingDefinition K)

/-- The global log volume of clause 1 as Sernau's `ConvexLogVolume`. -/
def J : ConvexLogVolume K where
  toLogVolume := W.height
  one := W.one
  invariant := W.invariant
  convexOn := W.convexOn

/-- Homogeneity of the global log volume. -/
def Homogeneous : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ K}, v.mulVec.Surjective →
    ∀ c > (0 : ℝ≥0), ∀ p, W.height.vol v (c • p) = c * W.height.vol v p

/-- Chernoff's upper tail for the layer. -/
def ChernoffTail : Prop :=
  ∀ g a, W.height.pairLogVolume (frame g a) 0 ≤ laplace a

/-- A working Definition with homogeneity and the Chernoff tail is a Schmidt datum. -/
def toSchmidtDatum (hom : W.Homogeneous) (tail : W.ChernoffTail) : SchmidtDatum K where
  J := W.J
  homogeneous := hom
  pairLogVolume_zero_le := tail
  Δ := W.Δ
  hasOrderGE := W.hasOrderGE
  sum_loss_mem_Icc := W.sum_loss_mem_Icc

/-- Its layer has the constant `layerConstant`. -/
theorem gaussianLayerWith (hom : W.Homogeneous) (tail : W.ChernoffTail) :
    (W.toSchmidtDatum hom tail).GaussianLayerWith W.layerConstant := W.layer

/-- The exponent read off the layer constant: the least `τ` with `exp (-5) ≤ 2 ^ τ c`. -/
def layerExp : ℕ :=
  Nat.find (SchmidtDatum.exists_layerExp W.layerConstant_pos)

theorem exp_le_two_pow_layerExp_mul : Real.exp (-5) ≤ 2 ^ W.layerExp * W.layerConstant :=
  Nat.find_spec (SchmidtDatum.exists_layerExp W.layerConstant_pos)

/-- The Definition at `K` with exponent `layerExp`, from homogeneity and the Chernoff tail alone. -/
@[instance_reducible]
def hasDefinitionAt (hom : W.Homogeneous) (tail : W.ChernoffTail) : HasDefinitionAt K where
  layerExp := W.layerExp
  exists_gaussianLayer := ⟨W.toSchmidtDatum hom tail, fun g ξ h =>
    W.exp_le_two_pow_layerExp_mul.trans
      (mul_le_mul_of_nonneg_left (W.layer g ξ h) (by positivity))⟩

end WorkingDefinition

/-- **abc from a layer of any constant `c > 0`**, explicit form, for a Schmidt datum over `ℚ`: with
`τ` such that `exp (-5) ≤ 2 ^ τ c`, for coprime `a + b = c'` and `ε = 1 / (n + 1)`,
`c' ≤ exp (2 ^ 2 ^ (12 max(n, τ) + 89)) rad (a b c') ^ (1 + ε)`. -/
theorem abc_explicit_of_gaussianLayerAt (D : SchmidtDatum ℚ) (τ : ℕ) (layer : D.GaussianLayerAt τ)
    (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b) (add_eq : a + b = c) :
    c ≤ Real.exp (2 ^ 2 ^ (12 * max n τ + 89)) *
      (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ) := by
  letI : HasDefinitionAt ℚ := ⟨τ, D, layer⟩
  have h := Theorems.abc_explicit n ha hb coprime add_eq
  -- Rewrite the exponent instead of unifying: the numerals are too large to unfold.
  rwa [show Abc.τ = τ from rfl] at h

/-- **abc from a Schmidt datum over `ℚ` whose layer has any constant `c > 0`.** -/
theorem abc_of_gaussianLayerWith (D : SchmidtDatum ℚ) {c : ℝ} (hc : 0 < c)
    (layer : D.GaussianLayerWith c) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      c ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε) :=
  let ⟨τ, layerAt⟩ := layer.exists_gaussianLayerAt hc
  haveI : HasDefinitionAt ℚ := ⟨τ, D, layerAt⟩
  Theorems.abc hε

/-- **The working Definition over `ℚ` with a bare constant `c > 0` gives abc**, explicitly: with
`τ = W.layerExp` (least with `exp (-5) ≤ 2 ^ τ c`) and `ε = 1 / (n + 1)`,
`c' ≤ exp (2 ^ 2 ^ (12 max(n, τ) + 89)) rad (a b c') ^ (1 + ε)`. No `LayerScale` hypothesis. -/
theorem abc_explicit_of_workingDefinition (W : WorkingDefinition ℚ) (hom : W.Homogeneous)
    (tail : W.ChernoffTail) (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b)
    (add_eq : a + b = c) :
    c ≤ Real.exp (2 ^ 2 ^ (12 * max n W.layerExp + 89)) *
      (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ) := by
  letI := W.hasDefinitionAt hom tail
  have h := Theorems.abc_explicit n ha hb coprime add_eq
  rwa [show Abc.τ = W.layerExp from rfl] at h

/-- **The working Definition over `ℚ` with a bare constant `c > 0` gives abc** (`ε` form). -/
theorem abc_of_workingDefinition (W : WorkingDefinition ℚ) (hom : W.Homogeneous)
    (tail : W.ChernoffTail) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      c ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε) :=
  haveI := W.hasDefinitionAt hom tail
  Theorems.abc hε

end LayerConstant
